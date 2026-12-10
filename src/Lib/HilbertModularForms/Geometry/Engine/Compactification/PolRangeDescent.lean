module

public import Lib.AlgebraicGeometry.Degeneration.UniformizationCorePeriod
public import Lib.AlgebraicGeometry.Degeneration.UniformizationPoints
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.TorsionUniformization
import Lib.AlgebraicGeometry.Degeneration.BLExtendBaseChange
import Lib.AlgebraicGeometry.Degeneration.BLExtendUnitHom
import Lib.AlgebraicGeometry.Degeneration.TorusExtension
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.TypeStar

/-!
# Galois Descent and Torsion Counting Helpers for `polRange_index_le`

Provides:
1. `uniformization_thickHomOn`: extracts `ThickHomOnSpectral` on `w.u_gF₁` over any finite
   extension `F / F₁`.
2. `evalChar_eq_one_on_ker_imp_zero`: period-lattice `det ≠ 0` criterion showing a character
   trivial on `Y` is `0`.
3. `card_torsion_of_roots`: counts `M`-torsion points of `(Kˣ)^g ⧸ Y` as `M^(2g)` when `K` has
   `M`-th roots of a basis `b` of `Y` and all `M`-th roots of unity.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry Lib.AlgebraicGeometry.Degeneration
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField Pointwise CategoryTheory.Obj CategoryTheory.MonObj Matrix

namespace Lib.HilbertModularForms.Geometry.Engine

section DescentHelpers

theorem uniformization_thickHomOn
    {V' E' : Type} [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [IsAdicComplete (IsLocalRing.maximalIdeal V') V'] [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    {g : ℕ} {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜] {κ : Type} [Fintype κ]
    {L_E : New.LineBundle ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).left κ}
    {M_tor : ℕ} {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
    [CharZero F₁] [Algebra E' F₁] [NormedAlgebra (DVRFrac V' E') F₁]
    [IsCommMonObj ((Over.pullback (Spec.algebraMap E' F₁)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜))]
    (w : UniformizationPointsWitness (g := g) V' E' 𝒜 L_E M_tor F₁)
    (F : Type) [Field F] [Algebra F₁ F] [Module.Finite F₁ F] :
    ThickHomOnSpectral ((Over.pullback (Spec.algebraMap E' F₁)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜))
      w.u_gF₁ w.δ F := by
  let _ : NontriviallyNormedField F := spectralNorm.nontriviallyNormedField F₁ F
  let _ : IsUltrametricDist F := isUltrametricDist_spectralNorm F₁ F
  let _ : CompleteSpace F := completeSpace_spectralNorm F₁ F
  let _ : NormedAlgebra F₁ F := spectralNorm.normedAlgebra F₁ F
  let A_F₁ := (Over.pullback (Spec.algebraMap E' F₁)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜)
  have hle_th : symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) (Real.rpow_pos_of_pos w.hϖ0 _)
      (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) g 2 ≤ w.r_h := w.hr_thick_h
  have hle_rg : symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) (Real.rpow_pos_of_pos w.hϖ0 _)
      (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) g 2 ≤ w.r_g :=
    hle_th.trans w.hr_hle
  refine ⟨fun i ↦ ⟨(hle_rg i).1.trans (w.hδ_lo i), (w.hδ_hi i).trans (hle_rg i).2⟩,
    fun x y hx hy hxy hxδ hyδ hxyδ ↦ ?_, fun x hx hxu h1 ↦ ?_⟩
  · have hm : ∀ (z : Fin g → Fˣ), z ∈ torusPolyannulus F g w.δ →
        ∀ i, w.r_h.ρ i ≤ ‖(z i : F)‖ ∧ ‖(z i : F)‖ ≤ w.r_h.R i := fun z hz i ↦
      ⟨(hle_th i).1.trans ((w.hδ_lo i).trans (hz i).1), ((hz i).2.trans (w.hδ_hi i)).trans (hle_th i).2⟩
    have hmul := (w.hu_gF₁_hom.baseChange F).eval_mul F x y (hm x hxδ) (hm y hyδ)
    let idOver : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ Over.mk (Spec.algebraMap F F) :=
      Over.homMk (𝟙 _) (by dsimp [Spec.algebraMap]; simp)
    have hpt (z : Fin g → Fˣ) (hz : ∀ i, w.r_g.ρ i ≤ ‖(z i : F)‖ ∧ ‖(z i : F)‖ ≤ w.r_g.R i) :
        thickEvalPt A_F₁ w.u_gF₁ F z hz =
          idOver ≫ specOver (K := F) (Polyannulus.eval (L := F) w.r_g z hz) ≫ baseChangePolyPt F₁ F A_F₁ w.u_gF₁ := by
      refine Over.OverMorphism.ext (Limits.pullback.hom_ext ?_ ((Over.w _).trans (Over.w _).symm))
      rw [thickEvalPt_fst, Over.comp_left, show idOver.left = 𝟙 _ from rfl, Category.id_comp,
        specOver_eval_baseChangePolyPt_left_fst]; rfl
    rw [hpt (x * y) hxy, hpt x hx, hpt y hy, hmul, MonObj.comp_mul]
  · rw [thickEvalPt_eq_one_iff] at h1
    exact w.hu_inj_unit_fin F x hx hxu h1

lemma evalChar_eq_one_on_ker_imp_zero
    {g : ℕ} {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {Y : Subgroup (Fin g → Kˣ)} (hY : IsPeriodLattice Y)
    {χ : Fin g → ℤ} (hχ : ∀ y : Y, evalChar χ y.1 = 1) : χ = 0 := by
  obtain ⟨b, hb_lin, _⟩ := hY.exists_basis
  let B : Matrix (Fin g) (Fin g) ℝ := Matrix.of fun j i ↦ logNorm (b j).1 i
  have hB_det : B.det ≠ 0 := fun hdet ↦ by
    obtain ⟨n, hn0, hn⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    exact hn0 (funext fun i ↦ Fintype.linearIndependent_iff.mp hb_lin n
      (funext fun k ↦ by simpa [B, Matrix.vecMul, dotProduct] using congrFun hn k) i)
  have hmulVec : B *ᵥ (fun i ↦ (χ i : ℝ)) = 0 := funext fun j ↦ by
    have hj := congrArg (fun u : Kˣ ↦ -Real.log ‖(u : K)‖) (hχ (b j))
    rw [neg_log_norm_evalChar, Units.val_one, norm_one, Real.log_one, neg_zero] at hj
    simpa [B, Matrix.mulVec, dotProduct, mul_comm] using hj
  have hχR : (fun i ↦ (χ i : ℝ)) = 0 := Matrix.eq_zero_of_mulVec_eq_zero hB_det hmulVec
  exact funext fun i ↦ Int.cast_injective (α := ℝ) ((congrFun hχR i).trans Int.cast_zero.symm)

lemma card_torsion_of_roots
    {g : ℕ} {K : Type*} [Field K] [CharZero K]
    {Y : Subgroup (Fin g → Kˣ)} {b : Fin g → Y}
    (hb_span : Subgroup.closure (Set.range fun j ↦ (b j).1) = Y)
    (eY : Y ≃* Multiplicative (Fin g → ℤ))
    {M : ℕ} (hM : 0 < M) (hroots : ∀ j i, ∃ r : Kˣ, r ^ M = (b j).1 i)
    (_hζ : ∃ ζ : K, IsPrimitiveRoot ζ M) (hcard_roots : Nat.card {x : Kˣ // x ^ M = 1} = M) :
    Nat.card (torsionSubgroup ((Fin g → Kˣ) ⧸ Y) mul_comm M) = M ^ (2 * g) := by
  classical
  let powImg : Subgroup (Fin g → Kˣ) :=
    { carrier := {y | ∃ z : Fin g → Kˣ, z ^ M = y}, one_mem' := ⟨1, one_pow M⟩
      mul_mem' := by rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩; exact ⟨z₁ * z₂, mul_pow z₁ z₂ M⟩
      inv_mem' := by rintro _ ⟨z, rfl⟩; exact ⟨z⁻¹, inv_pow z M⟩ }
  let powY : Subgroup Y :=
    { carrier := {y | ∃ z : Y, z ^ M = y}, one_mem' := ⟨1, one_pow M⟩
      mul_mem' := by rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩; exact ⟨z₁ * z₂, mul_pow z₁ z₂ M⟩
      inv_mem' := by rintro _ ⟨z, rfl⟩; exact ⟨z⁻¹, inv_pow z M⟩ }
  let f : torsionSubgroup ((Fin g → Kˣ) ⧸ Y) mul_comm M →* Y ⧸ powY :=
    { toFun q := QuotientGroup.mk ⟨(Quotient.out q.1) ^ M, by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, QuotientGroup.out_eq']; exact q.2⟩
      map_one' := (QuotientGroup.eq_one_iff _).mpr ⟨⟨Quotient.out (1 : (Fin g → Kˣ) ⧸ Y),
        (QuotientGroup.eq_one_iff _).mp (QuotientGroup.out_eq' _)⟩, Subtype.ext (by simp)⟩
      map_mul' q₁ q₂ := by
        rw [← QuotientGroup.mk_mul, QuotientGroup.eq]
        have hd : (Quotient.out (q₁.1 * q₂.1))⁻¹ * (Quotient.out q₁.1 * Quotient.out q₂.1) ∈ Y := by
          rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_mul,
            QuotientGroup.out_eq', QuotientGroup.out_eq', QuotientGroup.out_eq', inv_mul_cancel]
        exact ⟨⟨_, hd⟩, Subtype.ext (by simp [mul_pow, inv_pow])⟩ }
  have hf_mk (x : Fin g → Kˣ) (hx : x ^ M ∈ Y) :
      f ⟨QuotientGroup.mk x, by change QuotientGroup.mk x ^ M = 1; rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hx⟩ =
        QuotientGroup.mk ⟨x ^ M, hx⟩ := by
    dsimp only [f, MonoidHom.coe_mk, OneHom.coe_mk]; rw [QuotientGroup.eq]
    have hd : (Quotient.out (QuotientGroup.mk (s := Y) x))⁻¹ * x ∈ Y := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.out_eq', inv_mul_cancel]
    exact ⟨⟨_, hd⟩, Subtype.ext (by simp [mul_pow, inv_pow])⟩
  let ι_ker : torsionSubgroup (Fin g → Kˣ) mul_comm M →* f.ker :=
    { toFun := fun ⟨t, ht⟩ ↦ ⟨⟨QuotientGroup.mk t, by change QuotientGroup.mk t ^ M = 1; rw [← QuotientGroup.mk_pow, ht, QuotientGroup.mk_one]⟩, by
        rw [MonoidHom.mem_ker, hf_mk t (by rw [show t ^ M = 1 from ht]; exact one_mem _), QuotientGroup.eq_one_iff]
        exact ⟨1, Subtype.ext (by simp; exact ht.symm)⟩⟩
      map_one' := Subtype.ext (Subtype.ext rfl), map_mul' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl) }
  have hι_bij : Function.Bijective ι_ker := ⟨(injective_iff_map_eq_one ι_ker).mpr fun ⟨t, ht⟩ h1 ↦ by
    have htY : t ∈ Y := (QuotientGroup.eq_one_iff _).mp (congrArg (fun z ↦ (z.1 : (Fin g → Kˣ) ⧸ Y)) h1)
    have het : eY ⟨t, htY⟩ ^ M = 1 := by rw [← map_pow, show (⟨t, htY⟩ : Y) ^ M = 1 from Subtype.ext ht, map_one]
    have h0 : Multiplicative.toAdd (eY ⟨t, htY⟩) = 0 := funext fun j ↦
      (mul_eq_zero.mp (by simpa [toAdd_pow, toAdd_one] using congrFun (congrArg Multiplicative.toAdd het) j)).resolve_left (Nat.cast_ne_zero.mpr hM.ne')
    exact Subtype.ext (congrArg (Subtype.val : Y → Fin g → Kˣ)
      (eY.injective ((Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)).trans (map_one eY).symm))),
    fun ⟨⟨q, hq⟩, hfq⟩ ↦ by
      obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
      have htM : t ^ M ∈ Y := (QuotientGroup.eq_one_iff _).mp (by rw [QuotientGroup.mk_pow]; exact hq)
      have hfq' : f ⟨QuotientGroup.mk t, hq⟩ = 1 := hfq
      rw [hf_mk t htM, QuotientGroup.eq_one_iff] at hfq'; obtain ⟨⟨z, hzY⟩, hzpow⟩ := hfq'
      refine ⟨⟨t * z⁻¹, by change _ ^ M = 1; have hv := congrArg Subtype.val hzpow; dsimp at hv; rw [mul_pow, inv_pow, hv, mul_inv_cancel]⟩,
        Subtype.ext (Subtype.ext (by change QuotientGroup.mk (t * z⁻¹) = QuotientGroup.mk t; rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, (QuotientGroup.eq_one_iff _).mpr hzY, inv_one, mul_one]))⟩⟩
  have hsurj : Function.Surjective f := fun q ↦ by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    have hsub : Subgroup.closure (Set.range fun j ↦ (b j).1) ≤ powImg := by
      rw [Subgroup.closure_le]; rintro _ ⟨j, rfl⟩; choose r hr using hroots j; exact ⟨r, funext fun i ↦ hr i⟩
    obtain ⟨t, ht⟩ := (hb_span ▸ hsub) y.2
    exact ⟨⟨QuotientGroup.mk t, by change QuotientGroup.mk t ^ M = 1; rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact ht ▸ y.2⟩,
      by rw [hf_mk t (ht ▸ y.2)]; congr 1; exact Subtype.ext ht⟩
  have hker_card : Nat.card f.ker = M ^ g := by
    let eT : torsionSubgroup (Fin g → Kˣ) mul_comm M ≃ (Fin g → {x : Kˣ // x ^ M = 1}) :=
      ⟨fun ⟨t, ht⟩ i ↦ ⟨t i, congr_fun ht i⟩, fun g ↦ ⟨fun i ↦ (g i).1, funext fun i ↦ (g i).2⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Nat.card_congr (MulEquiv.ofBijective ι_ker hι_bij).toEquiv, Nat.card_congr eT, Nat.card_fun, hcard_roots, Nat.card_fin]
  have hYm : Nat.card (Y ⧸ powY) = M ^ g := by
    have : NeZero M := ⟨hM.ne'⟩
    let qm : Y →* Multiplicative (Fin g → ZMod M) :=
      { toFun := fun y ↦ Multiplicative.ofAdd (fun j ↦ (Multiplicative.toAdd (eY y) j : ZMod M))
        map_one' := by ext j; simp
        map_mul' := fun _ _ ↦ by rw [← ofAdd_add]; congr 1; ext j; simp }
    have hqm_surj : Function.Surjective qm := fun z ↦
      ⟨eY.symm (Multiplicative.ofAdd (fun j ↦ (Multiplicative.toAdd z j).val)),
        Multiplicative.toAdd.injective (funext fun j ↦ by dsimp [qm]; simp)⟩
    have hqm_ker : qm.ker = powY := by
      ext y; simp only [MonoidHom.mem_ker, Subgroup.mem_mk, qm, powY]
      refine ⟨fun h ↦ ?_, fun ⟨z, hz⟩ ↦ Multiplicative.toAdd.injective (funext fun j ↦ by simp [← hz, ZMod.natCast_self])⟩
      choose c hc using fun j ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa [toAdd_one] using congr_fun (congr_arg Multiplicative.toAdd h) j)
      exact ⟨eY.symm (Multiplicative.ofAdd c), eY.injective (Multiplicative.toAdd.injective (funext fun j ↦ by simp [hc j]))⟩
    rw [← hqm_ker, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective qm hqm_surj).toEquiv,
      Nat.card_congr (Multiplicative.toAdd : Multiplicative (Fin g → ZMod M) ≃ (Fin g → ZMod M)),
      Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rwa [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hsurj).toEquiv, hYm, hker_card, ← pow_add, ← two_mul] at h1

lemma evalChar_inv {G : Type*} [CommGroup G] {g : ℕ} (m : Fin g → ℤ) (x : Fin g → G) :
    evalChar m x⁻¹ = (evalChar m x)⁻¹ := by simp [evalChar, Finset.prod_inv_distrib]

lemma evalChar_sub {G : Type*} [CommGroup G] {g : ℕ} (m n : Fin g → ℤ) (x : Fin g → G) :
    evalChar (m - n) x = evalChar m x * (evalChar n x)⁻¹ := by
  rw [sub_eq_add_neg, evalChar_add, evalChar_neg]

lemma evalChar_pow {G : Type*} [CommGroup G] {g : ℕ} (m : Fin g → ℤ) (x : Fin g → G) (k : ℕ) :
    evalChar m (x ^ k) = evalChar m x ^ k := by
  simp only [evalChar, Pi.pow_apply]
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]

lemma evalChar_zpow {G : Type*} [CommGroup G] {g : ℕ} (m : Fin g → ℤ) (x : Fin g → G) (k : ℤ) :
    evalChar m (x ^ k) = evalChar m x ^ k := by
  simp only [evalChar]
  rw [← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change (x i ^ k) ^ m i = (x i ^ m i) ^ k
  rw [← zpow_mul, mul_comm, zpow_mul]

lemma evalChar_zsmul {G : Type*} [CommGroup G] {g : ℕ} (k : ℤ) (m : Fin g → ℤ) (x : Fin g → G) :
    evalChar (k • m) x = evalChar m x ^ k := by
  simp only [evalChar, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← zpow_mul, mul_comm k, zpow_mul]

lemma evalChar_sum {G : Type*} [CommGroup G] {g : ℕ} {κ' : Type*} (s : Finset κ')
    (f : κ' → Fin g → ℤ) (x : Fin g → G) :
    evalChar (∑ i ∈ s, f i) x = ∏ i ∈ s, evalChar (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, evalChar_add, ih]

lemma evalChar_prod {G : Type*} [CommGroup G] {g : ℕ} {κ' : Type*} (s : Finset κ')
    (m : Fin g → ℤ) (f : κ' → Fin g → G) :
    evalChar m (∏ i ∈ s, f i) = ∏ i ∈ s, evalChar m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, evalChar_mul, ih]

private lemma exists_u_E1
    {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁] {g : ℕ}
    (A : Over (Spec (CommRingCat.of F₁))) [GrpObj A]
    {r_g : PolyannulusRadii g} (u_g : Over.mk (Spec.algebraMap F₁ (Polyannulus F₁ g r_g)) ⟶ A)
    (u_F₁ : (Fin g → F₁ˣ) →* (Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ A))
    {δ : ℝ} (hu_eval : ∀ (x : Fin g → F₁ˣ) (hx : ∀ i, r_g.ρ i ≤ ‖(x i : F₁)‖ ∧ ‖(x i : F₁)‖ ≤ r_g.R i),
      (∀ i, 1 - δ ≤ ‖(x i : F₁)‖ ∧ ‖(x i : F₁)‖ ≤ 1 + δ) →
      Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := F₁) r_g x hx).toRingHom) ≫ u_g.left = (u_F₁ x).left) :
    ∃ u_E₁ : (Fin g → F₁ˣ) →* (Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ (Over.pullback (Spec.algebraMap F₁ F₁)).obj A),
      u_E₁.ker = u_F₁.ker ∧
      ∀ (x : Fin g → F₁ˣ) (hx : ∀ i, r_g.ρ i ≤ ‖(x i : F₁)‖ ∧ ‖(x i : F₁)‖ ≤ r_g.R i),
        x ∈ torusPolyannulus F₁ g δ → u_E₁ x = thickEvalPt A u_g F₁ x hx := by
  classical
  have hid_spec : Spec.algebraMap F₁ F₁ = 𝟙 (Spec (CommRingCat.of F₁)) := by dsimp only [Spec.algebraMap]; simp
  let eT : (Over.map (Spec.algebraMap F₁ F₁)).obj (Over.mk (𝟙 (Spec (CommRingCat.of F₁)))) ⟶
      Over.mk (𝟙 (Spec (CommRingCat.of F₁))) :=
    Over.homMk (𝟙 _) (by simp [hid_spec])
  have : IsIso eT := ⟨Over.homMk (𝟙 _) (by simp [hid_spec]),
    Over.OverMorphism.ext (Category.id_comp _), Over.OverMorphism.ext (Category.id_comp _)⟩
  let q_id := TauCeti.GroupScheme.baseChangePointMulEquiv (Spec.algebraMap F₁ F₁) (Grp.mk A)
    (Over.mk (𝟙 (Spec (CommRingCat.of F₁))))
  let u_E₁ : (Fin g → F₁ˣ) →* (Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ (Over.pullback (Spec.algebraMap F₁ F₁)).obj A) :=
    { toFun := fun x ↦ q_id.symm (eT ≫ u_F₁ x)
      map_one' := by
        rw [map_one u_F₁]
        change q_id.symm (eT ≫ (1 : Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ A)) = 1
        rw [MonObj.comp_one]; exact map_one q_id.symm
      map_mul' := fun x y ↦ by
        rw [map_mul u_F₁]
        change q_id.symm (eT ≫ (u_F₁ x * u_F₁ y)) = q_id.symm (eT ≫ u_F₁ x) * q_id.symm (eT ≫ u_F₁ y)
        rw [MonObj.comp_mul]; exact map_mul q_id.symm _ _ }
  refine ⟨u_E₁, Subgroup.ext fun x ↦ ?_, fun x hx hxδ ↦ ?_⟩
  · change q_id.symm (eT ≫ u_F₁ x) = 1 ↔ u_F₁ x = 1
    rw [← map_one q_id.symm, q_id.symm.injective.eq_iff]
    exact ⟨fun h ↦ (cancel_epi eT).1 (h.trans (MonObj.comp_one eT).symm), fun h ↦ by rw [h, MonObj.comp_one]⟩
  · refine pullbackPts_ext A _ _ ?_
    rw [thickEvalPt_fst, hu_eval x hx fun i ↦ hxδ i]
    have hq := TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left (Spec.algebraMap F₁ F₁) (Grp.mk A)
      (Over.mk (𝟙 (Spec (CommRingCat.of F₁)))) (u_E₁ x)
    change (q_id (q_id.symm (eT ≫ u_F₁ x))).left = _ at hq
    rw [q_id.apply_symm_apply] at hq
    exact hq.symm.trans (Category.id_comp _)

lemma dvrFrac_spectralNorm_eq_norm (V' E' F₁ : Type) [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [IsAdicComplete (IsLocalRing.maximalIdeal V') V'] [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
    [NormedAlgebra (DVRFrac V' E') F₁] [Module.Finite (DVRFrac V' E') F₁] (z : F₁) :
    @norm F₁ (spectralNorm.normedField (DVRFrac V' E') F₁).toNorm z = ‖z‖ :=
  have h_alg : Algebra.IsAlgebraic (DVRFrac V' E') F₁ := Algebra.IsAlgebraic.of_finite _ _
  (norm_spectralNormedField (K := DVRFrac V' E') z).trans
    (TauCeti.norm_eq_spectralNorm (DVRFrac V' E') (h_alg.isAlgebraic z)).symm

theorem exists_descent_raw
    {V' E' : Type} [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [IsAdicComplete (IsLocalRing.maximalIdeal V') V'] [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    {g : ℕ} {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
    [CharZero F₁] [NormedAlgebra (DVRFrac V' E') F₁] (hfin_F₁ : Module.Finite (DVRFrac V' E') F₁)
    (A : Over (Spec (CommRingCat.of F₁))) [GrpObj A] [IsCommMonObj A]
    {r_g : PolyannulusRadii g} (u_g : Over.mk (Spec.algebraMap F₁ (Polyannulus F₁ g r_g)) ⟶ A)
    (u_F₁ : (Fin g → F₁ˣ) →* (Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ A))
    (b : Fin g → Fin g → F₁ˣ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hT : ∀ (F : Type) [Field F] [Algebra F₁ F] [Module.Finite F₁ F], ThickHomOnSpectral A u_g δ F)
    (π_box : F₁ˣ) (hπ_lo : (1 + δ)⁻¹ ≤ ‖(π_box : F₁)‖) (hπ_lt : ‖(π_box : F₁)‖ < 1)
    (hu_eval : ∀ (x : Fin g → F₁ˣ) (hx : ∀ i, r_g.ρ i ≤ ‖(x i : F₁)‖ ∧ ‖(x i : F₁)‖ ≤ r_g.R i),
      (∀ i, 1 - δ ≤ ‖(x i : F₁)‖ ∧ ‖(x i : F₁)‖ ≤ 1 + δ) →
      Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := F₁) r_g x hx).toRingHom) ≫ u_g.left = (u_F₁ x).left)
    {M : ℕ} (hM_pos : 0 < M) :
    ∃ (F₂ : Type) (_ : Field F₂) (_ : Algebra F₁ F₂) (_ : Module.Finite F₁ F₂) (_ : IsGalois F₁ F₂),
      let _ : NormedField F₂ := spectralNorm.normedField F₁ F₂
      let _ : IsUltrametricDist F₂ := isUltrametricDist_spectralNorm F₁ F₂
      let _ : CompleteSpace F₂ := completeSpace_spectralNorm F₁ F₂
      let _ : NormedAlgebra F₁ F₂ := spectralNorm.normedAlgebra F₁ F₂
      ∃ u_F₂ : (Fin g → F₂ˣ) →* (Over.mk (𝟙 (Spec (CommRingCat.of F₂))) ⟶ (Over.pullback (Spec.algebraMap F₁ F₂)).obj A),
        (∀ (x : Fin g → F₂ˣ) (hx : ∀ i, r_g.ρ i ≤ ‖(x i : F₂)‖ ∧ ‖(x i : F₂)‖ ≤ r_g.R i),
          x ∈ torusPolyannulus F₂ g δ → u_F₂ x = thickEvalPt A u_g F₂ x hx) ∧
        u_F₂.ker = u_F₁.ker.map (torusMap (algebraMap F₁ F₂) g) ∧
        (∀ j i, ∃ r : F₂ˣ, r ^ M = Units.map (algebraMap F₁ F₂).toMonoidHom (b j i)) ∧
        (∃ ζ : F₂, IsPrimitiveRoot ζ M) ∧
        Nat.card {ζ : F₂ˣ // ζ ^ M = 1} = M := by
  classical
  have : Module.Finite (DVRFrac V' E') F₁ := hfin_F₁
  obtain ⟨F₂, instF₂F, instF₂A, instF₂M, instF₂G, hroots_b, hζ₂, hcard_roots₂⟩ :=
    exists_galois_splitting_ext_for_periods F₁ b hM_pos
  let : Algebra (DVRFrac V' E') F₂ := (RingHom.comp (algebraMap F₁ F₂) (algebraMap (DVRFrac V' E') F₁)).toAlgebra
  have : IsScalarTower (DVRFrac V' E') F₁ F₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite (DVRFrac V' E') F₂ := Module.Finite.trans F₁ F₂
  have h_alg_F₁ : Algebra.IsAlgebraic (DVRFrac V' E') F₁ := Algebra.IsAlgebraic.of_finite _ _
  have h_alg_F₁F₂ : Algebra.IsAlgebraic F₁ F₂ := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨π₁, _, hπ₁_hi, hπ₁_val, hπ₁_max⟩ := exists_uniformizer_of_finite_ext (V := V') (E := E') (F := F₁)
  have heq_dvr : ∀ z : F₁, @norm F₁ (spectralNorm.normedField (DVRFrac V' E') F₁).toNorm z = ‖z‖ := fun z ↦
    (norm_spectralNormedField (K := DVRFrac V' E') z).trans
      (TauCeti.norm_eq_spectralNorm (DVRFrac V' E') (h_alg_F₁.isAlgebraic z)).symm
  have hπ₁_lo : (1 + δ)⁻¹ ≤ ‖(π₁ : F₁)‖ :=
    hπ_lo.trans ((heq_dvr _).symm.trans_le ((hπ₁_max π_box ((heq_dvr _).symm ▸ hπ_lt)).trans_eq (heq_dvr _)))
  obtain ⟨u_E₁, hu_E₁_ker, hu_E₁⟩ := exists_u_E1 A u_g u_F₁ hu_eval
  obtain ⟨u_F₂, hu_F₂_eval_pt, hu_F₂_ker⟩ := galois_descent_of_thick_hom (V := V') (E := E') (K₁ := F₁) (E₁ := F₁) (F₁ := F₂)
    A u_g (δ := δ) hδ0 hδ1 hT π₁ hπ₁_lo (heq_dvr _ ▸ hπ₁_hi)
    (fun x ↦ by obtain ⟨k, hk⟩ := hπ₁_val x; exact ⟨k, by rw [← heq_dvr, ← heq_dvr, hk]⟩)
    u_E₁ hu_E₁
  exact ⟨F₂, instF₂F, instF₂A, instF₂M, instF₂G, u_F₂, hu_F₂_eval_pt,
    hu_F₂_ker.trans (congrArg (Subgroup.map _) hu_E₁_ker), hroots_b, hζ₂, hcard_roots₂⟩

end DescentHelpers

end Lib.HilbertModularForms.Geometry.Engine
