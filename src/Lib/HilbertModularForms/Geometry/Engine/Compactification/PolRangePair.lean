module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeSNF
import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeDescent
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Explicit Torsion Representatives and Alternating Pairing Matrix

For a `UniformizationPointsWitness w` and `PolRangeSNFData w` (`D := [ℤ^g : w.a.polRange]`),
constructs:
1. `PolRangeRep`: primitive `D`-th root `ζ_u`, `D`-th roots `r_pt` of the basis periods `w.b`,
   basis matrix `A j k = w.a.φ (w.b j) k` of `w.a.polRange.toIntSubmodule`, and alternating matrix `C`.
2. `qRep_bijective`: explicit bijection `(Fin g → ZMod D) × (Fin g → ZMod D) ≃
   torsionSubgroup ((Fin g → F₂ˣ) ⧸ snf.u_F₂.ker) mul_comm D`.
3. `commutator_eq_one_of_ker`: every vector in the mod-`D` kernel of `fromBlocks 0 (-Aᵀ) A (-C)`
   annihilates the commutator pairing with every `(u₂, v₂)`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  Over TauCeti.AlgebraicGeometry Lib.AlgebraicGeometry.Degeneration
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New
open scoped nonZeroDivisors Pointwise Matrix CategoryTheory.Obj CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

section TorsionPair
variable {V' E' : Type} [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
  [IsAdicComplete (IsLocalRing.maximalIdeal V') V'] [Field E'] [Algebra V' E'] [IsFractionRing V' E']
  {g : ℕ} {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜] {κ : Type} [Fintype κ]
  {L_E : New.LineBundle ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).left κ}
  {M_tor : ℕ} {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
  [CharZero F₁] [Algebra E' F₁] [NormedAlgebra (DVRFrac V' E') F₁]

private lemma logNorm_mul {K : Type*} [NormedField K] (x y : Fin g → Kˣ) :
    logNorm (x * y) = logNorm x + logNorm y := funext fun i ↦ by
  change -Real.log ‖((x i : K) * (y i : K))‖ = -Real.log ‖(x i : K)‖ + -Real.log ‖(y i : K)‖
  rw [norm_mul, Real.log_mul (norm_pos_iff.mpr (Units.ne_zero (x i))).ne'
    (norm_pos_iff.mpr (Units.ne_zero (y i))).ne']
  ring

private lemma logNorm_inv {K : Type*} [NormedField K] (x : Fin g → Kˣ) :
    logNorm x⁻¹ = -logNorm x := funext fun i ↦ by
  simp only [logNorm, Pi.inv_apply, Pi.neg_apply, Units.val_inv_eq_inv_val, norm_inv,
    Real.log_inv, neg_neg]

private lemma coe_prod_sub {G : Type*} [CommGroup G] (H : Subgroup G) {J : Type*} (s : Finset J) (f : J → H) :
    ((∏ j ∈ s, f j : H) : G) = ∏ j ∈ s, (f j : G) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Subgroup.coe_mul, ih]

private lemma logNorm_zpow {K : Type*} [NormedField K] (x : Fin g → Kˣ) (k : ℤ) :
    logNorm (x ^ k) = (k : ℝ) • logNorm x := funext fun i ↦ by
  simp only [logNorm, Pi.smul_apply, smul_eq_mul]
  rw [show ((x ^ k) i : K) = (x i : K) ^ k from Units.val_zpow_eq_zpow_val _ _,
    norm_zpow, Real.log_zpow]; ring

private lemma logNorm_prod {K : Type*} {J : Type*} [NormedField K] (s : Finset J) (f : J → Fin g → Kˣ) :
    logNorm (∏ j ∈ s, f j) = ∑ j ∈ s, logNorm (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact funext fun i ↦ by simp [logNorm]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, logNorm_mul, ih]

private lemma prod_zpow_eq {M : Type*} [CommGroup M] {J : Type*} (s : Finset J) (a : M) (f : J → ℤ) :
    ∏ j ∈ s, a ^ f j = a ^ ∑ j ∈ s, f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add]

private lemma evalChar_torusMap {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    (χ : Fin g → ℤ) (y : Fin g → Kˣ) :
    evalChar χ (torusMap φ g y) = Units.map φ.toMonoidHom (evalChar χ y) := by
  have h1 : ∀ i : Fin g, (Units.map φ.toMonoidHom (y i)) ^ χ i = Units.map φ.toMonoidHom (y i ^ χ i) :=
    fun i ↦ (MonoidHom.map_zpow (Units.map φ.toMonoidHom) (y i) (χ i)).symm
  unfold evalChar AlgebraicGeometry.Degeneration.torusMap
  change ∏ i : Fin g, (Units.map φ.toMonoidHom (y i)) ^ χ i = Units.map φ.toMonoidHom (∏ i : Fin g, y i ^ χ i)
  rw [map_prod]; exact Finset.prod_congr rfl fun i _ ↦ h1 i

/-- Bundled coordinates, primitive root, period roots, and alternating matrix at level `D`. -/
structure PolRangeRep (w : UniformizationPointsWitness (g := g) V' E' 𝒜 L_E M_tor F₁)
    (snf : PolRangeSNFData w) where
  ζ_u : snf.F₂ˣ
  hζ_prim : IsPrimitiveRoot (ζ_u : snf.F₂) snf.D
  r_pt : Fin g → Fin g → snf.F₂ˣ
  hr_pow : ∀ j i, (r_pt j i) ^ snf.D = Units.map (algebraMap F₁ snf.F₂).toMonoidHom ((w.b j).1 i)
  A : Matrix (Fin g) (Fin g) ℤ
  hA_def : A = fun j k ↦ w.a.φ (w.b j) k
  b_N : Module.Basis (Fin g) ℤ w.a.polRange.toIntSubmodule
  hb_N : ∀ j : Fin g, (b_N j : Fin g → ℤ) = A j
  C : Matrix (Fin g) (Fin g) ℤ
  hC_skew : ∀ j l : Fin g, C l j = -C j l
  hC_pair : ∀ j l : Fin g,
    evalChar (w.a.φ (w.b j)) (r_pt l) * (evalChar (w.a.φ (w.b l)) (r_pt j))⁻¹ = ζ_u ^ C j l

private lemma exists_zeta_pow_of_pow_eq_one {F : Type*} [Field F] {D : ℕ} (hD : 0 < D)
    (ζ : Fˣ) (hζ : IsPrimitiveRoot (ζ : F) D) (x : Fˣ) (hx : x ^ D = 1) :
    ∃ k : ℕ, k < D ∧ ζ ^ k = x := by
  classical
  let T := {z : Fˣ // z ^ D = 1}
  let eFin : Fin D → T := fun k ↦ ⟨ζ ^ (k : ℕ), by rw [← Units.val_eq_one, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]⟩
  have he_inj : Function.Injective eFin := fun i j hij ↦ Fin.ext <| hζ.pow_inj i.isLt j.isLt <| by
    simpa [eFin] using congrArg (fun z : T ↦ (z.1 : F)) hij
  let P : Polynomial F := Polynomial.X ^ D - 1
  let emb : T ↪ P.roots.toFinset :=
    ⟨fun ⟨z, hz⟩ ↦ ⟨z, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hD 1)).mpr (by
      simp [← Units.val_pow_eq_pow_val, hz]))⟩,
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Units.ext (congrArg (Subtype.val : _ → F) h))⟩
  have : Finite T := Finite.of_injective _ emb.injective
  let _ := Fintype.ofFinite T
  have hdeg : P.natDegree = D := by
    rw [show P = Polynomial.X ^ D - Polynomial.C 1 by simp [P], Polynomial.natDegree_X_pow_sub_C]
  have hle : Fintype.card T ≤ D :=
    (Fintype.card_le_of_injective _ emb.injective).trans <| by
      simpa [hdeg] using (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)
  have hle' : Fintype.card (Fin D) ≤ Fintype.card T := Fintype.card_le_of_injective eFin he_inj
  have heq : Fintype.card (Fin D) = Fintype.card T := le_antisymm hle' (by rw [Fintype.card_fin]; exact hle)
  obtain ⟨⟨k, hk⟩, hke⟩ := ((Fintype.bijective_iff_injective_and_card eFin).mpr ⟨he_inj, heq⟩).2 ⟨x, hx⟩
  exact ⟨k, hk, congrArg Subtype.val hke⟩

lemma exists_polRangeRep (w : UniformizationPointsWitness (g := g) V' E' 𝒜 L_E M_tor F₁)
    (snf : PolRangeSNFData w) : Nonempty (PolRangeRep w snf) := by
  classical
  obtain ⟨ζ, hζ⟩ := snf.hζ₂
  have hζ_prim : IsPrimitiveRoot ζ snf.D := snf.hM_eq ▸ hζ
  have hζ0 : ζ ≠ 0 := fun h0 ↦ by
    have h1 := hζ_prim.pow_eq_one; rw [h0, zero_pow snf.hD_pos.ne'] at h1; exact zero_ne_one h1
  let ζ_u : snf.F₂ˣ := Units.mk0 ζ hζ0
  have hr_ex : ∀ j i, ∃ r : snf.F₂ˣ, r ^ snf.D = Units.map (algebraMap F₁ snf.F₂).toMonoidHom ((w.b j).1 i) :=
    fun j i ↦ snf.hM_eq ▸ snf.hroots_b j i
  choose r_pt hr_pow using hr_ex
  let A : Matrix (Fin g) (Fin g) ℤ := fun j k ↦ w.a.φ (w.b j) k
  let fN : (Fin g → ℤ) →ₗ[ℤ] w.a.polRange.toIntSubmodule :=
    { toFun := fun z ↦ ⟨w.a.φ (∏ j : Fin g, w.b j ^ z j), w.a.mem_polRange.mpr ⟨_, rfl⟩⟩
      map_add' := fun z₁ z₂ ↦ Subtype.ext (by
        change w.a.φ _ = w.a.φ _ + w.a.φ _
        simp_rw [Pi.add_apply, zpow_add, Finset.prod_mul_distrib, w.a.φ_mul])
      map_smul' := fun c z ↦ Subtype.ext (by
        change w.a.φ _ = c • w.a.φ _
        simp_rw [Pi.smul_apply, smul_eq_mul, mul_comm c _, zpow_mul, Finset.prod_zpow, w.a.φ_zpow]) }
  have hfN_inj : Function.Injective fN := (injective_iff_map_eq_zero fN).mpr fun z hz ↦ by
    have h1 : (∏ j : Fin g, (w.b j).1 ^ z j) = 1 := by
      have hp := congrArg Subtype.val (w.ha_inj ((congrArg Subtype.val hz).trans w.a.φ_one.symm))
      rw [coe_prod_sub, OneMemClass.coe_one] at hp
      simpa only [SubgroupClass.coe_zpow] using hp
    have hlog : ∑ j : Fin g, (z j : ℝ) • logNorm (w.b j).1 = 0 := by
      have hl1 := congrArg logNorm h1
      have h0 : logNorm (1 : Fin g → F₁ˣ) = 0 := funext fun _ ↦ by simp [logNorm]
      rw [logNorm_prod, h0] at hl1
      simpa only [logNorm_zpow] using hl1
    have hlin := linearIndependent_iff'.mp w.hb_lin Finset.univ (fun j ↦ (z j : ℝ)) hlog
    exact funext fun j ↦ Int.cast_injective (α := ℝ) ((hlin j (Finset.mem_univ j)).trans Int.cast_zero.symm)
  have hfN_surj : Function.Surjective fN := fun ⟨χ, y, hy⟩ ↦ by
    have hy_cl : y.1 ∈ Subgroup.closure (Set.range fun j ↦ (w.b j).1) := w.hb_span.symm ▸ y.2
    obtain ⟨c, hc⟩ := mem_closure_range_iff_prod_zpow (fun j ↦ (w.b j).1) hy_cl
    refine ⟨c, Subtype.ext (hy ▸ congrArg w.a.φ (Subtype.ext (by simpa [Subgroup.coe_prod] using hc)))⟩
  let b_N : Module.Basis (Fin g) ℤ w.a.polRange.toIntSubmodule :=
    (Pi.basisFun ℤ (Fin g)).map (LinearEquiv.ofBijective fN ⟨hfN_inj, hfN_surj⟩)
  have hb_N : ∀ j : Fin g, (b_N j : Fin g → ℤ) = A j := fun j ↦ by
    change w.a.φ (∏ k : Fin g, w.b k ^ (Pi.basisFun ℤ (Fin g) j k)) = A j
    rw [Finset.prod_eq_single j (fun k _ hkj ↦ by simp [Pi.basisFun_apply, hkj])
      (fun h ↦ (h (Finset.mem_univ j)).elim)]
    simp [Pi.basisFun_apply, A]
  let q (j l : Fin g) : snf.F₂ˣ :=
    evalChar (w.a.φ (w.b j)) (r_pt l) * (evalChar (w.a.φ (w.b l)) (r_pt j))⁻¹
  have hq_pow (j l : Fin g) : q j l ^ snf.D = 1 := by
    have hterm (a b : Fin g) : evalChar (w.a.φ (w.b a)) (r_pt b) ^ snf.D =
        Units.map (algebraMap F₁ snf.F₂).toMonoidHom (evalChar (w.a.φ (w.b a)) (w.b b).1) := by
      have hrD : r_pt b ^ snf.D = torusMap (algebraMap F₁ snf.F₂) g (w.b b).1 := funext (hr_pow b)
      rw [← zpow_natCast, ← evalChar_zpow, zpow_natCast, hrD, evalChar_torusMap]
    rw [mul_pow, inv_pow, hterm j l, hterm l j, w.a.pairing_symm (w.b j) (w.b l), mul_inv_cancel]
  choose k_raw _ hk_raw using fun j l : Fin g ↦ exists_zeta_pow_of_pow_eq_one snf.hD_pos ζ_u hζ_prim (q j l) (hq_pow j l)
  let C : Matrix (Fin g) (Fin g) ℤ := fun j l ↦ if j < l then (k_raw j l : ℤ) else if l < j then -(k_raw l j : ℤ) else 0
  have hC_skew (j l : Fin g) : C l j = -C j l := by
    rcases lt_trichotomy j l with h | rfl | h
    · simp [C, h, h.not_gt]
    · simp [C]
    · simp [C, h, h.not_gt]
  have hC_pair (j l : Fin g) : q j l = ζ_u ^ C j l := by
    rcases lt_trichotomy j l with h | rfl | h
    · simp only [C, h, ↓reduceIte, zpow_natCast, (hk_raw j l).symm]
    · simp [C, q, mul_inv_cancel]
    · simp only [C, h.not_gt, ↓reduceIte, h, zpow_neg, zpow_natCast, hk_raw l j]
      simp [q, mul_comm]
  exact ⟨⟨ζ_u, hζ_prim, r_pt, hr_pow, A, rfl, b_N, hb_N, C, hC_skew, hC_pair⟩⟩

section RepOps
variable {w : UniformizationPointsWitness (g := g) V' E' 𝒜 L_E M_tor F₁} {snf : PolRangeSNFData w}
  (rep : PolRangeRep w snf)

def xRep (u v : Fin g → ZMod snf.D) : Fin g → snf.F₂ˣ :=
  (fun i ↦ rep.ζ_u ^ (u i).val) * ∏ j : Fin g, rep.r_pt j ^ (v j).val

def yRep (v : Fin g → ZMod snf.D) : w.u_F₁.ker :=
  ∏ j : Fin g, w.b j ^ (v j).val

def sumVec (u v : Fin g → ZMod snf.D) : Fin g ⊕ Fin g → ℤ :=
  Sum.elim (fun i ↦ ((u i).val : ℤ)) (fun j ↦ ((v j).val : ℤ))

lemma xRep_pow (u v : Fin g → ZMod snf.D) :
    xRep rep u v ^ snf.D = torusMap (algebraMap F₁ snf.F₂) g (yRep v).1 := by
  have hζD : rep.ζ_u ^ snf.D = 1 := Units.ext (by simp [rep.hζ_prim.pow_eq_one])
  have h1 : (fun i : Fin g ↦ rep.ζ_u ^ (u i).val) ^ snf.D = 1 := funext fun i ↦ by
    rw [Pi.pow_apply, Pi.one_apply, ← pow_mul, mul_comm, pow_mul, hζD, one_pow]
  have h2 : (∏ j : Fin g, rep.r_pt j ^ (v j).val) ^ snf.D =
      torusMap (algebraMap F₁ snf.F₂) g (yRep v).1 := by
    rw [← Finset.prod_pow]; refine funext fun i ↦ ?_
    rw [Finset.prod_apply]
    change ∏ j : Fin g, (rep.r_pt j i ^ (v j).val) ^ snf.D =
      Units.map (algebraMap F₁ snf.F₂).toMonoidHom ((yRep v).1 i)
    rw [yRep, coe_prod_sub, Finset.prod_apply, map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by
      change (rep.r_pt j i ^ (v j).val) ^ snf.D =
        Units.map (algebraMap F₁ snf.F₂).toMonoidHom ((w.b j).1 i ^ (v j).val)
      rw [← pow_mul, mul_comm, pow_mul, rep.hr_pow j i, map_pow]
  rw [xRep, mul_pow, h1, one_mul, h2]

def qRep (p : (Fin g → ZMod snf.D) × (Fin g → ZMod snf.D)) :
    torsionSubgroup ((Fin g → snf.F₂ˣ) ⧸ snf.u_F₂.ker) mul_comm snf.D :=
  ⟨QuotientGroup.mk (xRep rep p.1 p.2), by
    change QuotientGroup.mk (s := snf.u_F₂.ker) (xRep rep p.1 p.2) ^ snf.D = 1
    rw [← QuotientGroup.mk_pow, xRep_pow, QuotientGroup.eq_one_iff, snf.hu_F₂_ker]
    exact Subgroup.mem_map_of_mem _ (yRep p.2).2⟩

lemma qRep_bijective : Function.Bijective (qRep rep) := by
  have _ : NeZero snf.D := ⟨snf.hD_pos.ne'⟩
  have hinj : Function.Injective (qRep rep) := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hp
    have hker : (xRep rep u₁ v₁)⁻¹ * xRep rep u₂ v₂ ∈ snf.u_F₂.ker :=
      QuotientGroup.eq.mp (congrArg Subtype.val hp)
    have hker' : xRep rep u₁ v₁ * (xRep rep u₂ v₂)⁻¹ ∈ snf.u_F₂.ker := by
      rw [mul_comm]; exact Subgroup.inv_mem _ hker
    rw [snf.hu_F₂_ker] at hker'
    obtain ⟨y, hy, hy_eq⟩ := Subgroup.mem_map.mp hker'
    have hy_cl : y ∈ Subgroup.closure (Set.range fun j ↦ (w.b j).1) := w.hb_span.symm ▸ hy
    obtain ⟨c, hc⟩ := mem_closure_range_iff_prod_zpow (fun j ↦ (w.b j).1) hy_cl
    have hlog_lhs : logNorm (xRep rep u₁ v₁ * (xRep rep u₂ v₂)⁻¹) =
        ∑ j : Fin g, ((((v₁ j).val : ℝ) - ((v₂ j).val : ℝ)) / (snf.D : ℝ)) • logNorm (w.b j).1 := by
      have hζ_norm : ‖(rep.ζ_u : snf.F₂)‖ = 1 :=
        (pow_eq_one_iff_of_nonneg (norm_nonneg _) snf.hD_pos.ne').mp
          (by rw [← norm_pow, rep.hζ_prim.pow_eq_one, norm_one])
      have hlogζ (u : Fin g → ZMod snf.D) : logNorm (fun i ↦ rep.ζ_u ^ (u i).val) = 0 :=
        funext fun i ↦ by simp [logNorm, hζ_norm]
      have hlogr (j : Fin g) : logNorm (rep.r_pt j) = (snf.D : ℝ)⁻¹ • logNorm (w.b j).1 := funext fun i ↦ by
        have hrD : (snf.D : ℝ) * Real.log ‖(rep.r_pt j i : snf.F₂)‖ = Real.log ‖((w.b j).1 i : F₁)‖ := by
          rw [← Real.log_pow, ← norm_pow, ← Units.val_pow_eq_pow_val, rep.hr_pow j i]
          change Real.log ‖algebraMap F₁ snf.F₂ ((w.b j).1 i : F₁)‖ = _; rw [snf.hF₂_algMap_norm]
        simp only [logNorm, Pi.smul_apply, smul_eq_mul]
        rw [← hrD]; field_simp [Nat.cast_ne_zero.mpr snf.hD_pos.ne']
      rw [logNorm_mul, logNorm_inv, xRep, xRep, logNorm_mul, logNorm_mul, hlogζ, hlogζ, zero_add, zero_add,
        logNorm_prod, logNorm_prod, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← zpow_natCast, ← zpow_natCast, logNorm_zpow, logNorm_zpow, hlogr j, smul_smul, smul_smul, ← sub_smul]
      congr 1; simp only [Int.cast_natCast]; rw [div_eq_mul_inv]; ring
    have hlog_rhs : logNorm (torusMap (algebraMap F₁ snf.F₂) g y) =
        ∑ j : Fin g, (c j : ℝ) • logNorm (w.b j).1 := by
      rw [← hc, map_prod, logNorm_prod]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MonoidHom.map_zpow, logNorm_zpow]; congr 1
      exact funext fun i ↦ by
        change -Real.log ‖algebraMap F₁ snf.F₂ ((w.b j).1 i : F₁)‖ = -Real.log ‖((w.b j).1 i : F₁)‖
        rw [snf.hF₂_algMap_norm]
    have hdiff : ∑ j : Fin g, ((((v₁ j).val : ℝ) - ((v₂ j).val : ℝ)) / (snf.D : ℝ) - (c j : ℝ)) •
        logNorm (w.b j).1 = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← hlog_lhs, ← hlog_rhs, hy_eq, sub_self]
    have hlin := linearIndependent_iff'.mp w.hb_lin Finset.univ
      (fun j ↦ (((v₁ j).val : ℝ) - ((v₂ j).val : ℝ)) / (snf.D : ℝ) - (c j : ℝ)) hdiff
    have hcz_eq (j : Fin g) : ((v₁ j).val : ℤ) - ((v₂ j).val : ℤ) = (snf.D : ℤ) * c j := Int.cast_injective (α := ℝ) <| by
      have hj := sub_eq_zero.mp (hlin j (Finset.mem_univ j))
      have hD0 : (snf.D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr snf.hD_pos.ne'
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_mul, Int.cast_natCast]
      linarith [div_mul_cancel₀ (((v₁ j).val : ℝ) - ((v₂ j).val : ℝ)) hD0,
        congrArg (· * (snf.D : ℝ)) hj]
    have hc0 (j : Fin g) : c j = 0 := by
      have := hcz_eq j; have := ZMod.val_lt (v₁ j); have := ZMod.val_lt (v₂ j); nlinarith
    have hv_eq : v₁ = v₂ := funext fun j ↦
      ZMod.val_injective snf.D (Int.ofNat.inj (sub_eq_zero.mp (by simpa [hc0 j] using hcz_eq j)))
    have hy1 : y = 1 := by rw [← hc]; exact Finset.prod_eq_one fun j _ ↦ by rw [hc0 j, zpow_zero]
    have hx_eq : xRep rep u₁ v₁ = xRep rep u₂ v₂ := by rw [← mul_inv_eq_one, ← hy_eq, hy1, map_one]
    have hu_eq : u₁ = u₂ := funext fun i ↦
      ZMod.val_injective snf.D <| rep.hζ_prim.pow_inj (ZMod.val_lt (u₁ i)) (ZMod.val_lt (u₂ i)) <|
        congrArg Units.val (by simpa [xRep, hv_eq] using congrFun hx_eq i)
    exact Prod.ext hu_eq hv_eq
  have htor : Nat.card (torsionSubgroup ((Fin g → snf.F₂ˣ) ⧸ snf.u_F₂.ker) mul_comm snf.D) = snf.D ^ (2 * g) :=
    snf.hM_eq ▸ snf.hF₂_tor_card
  have : Finite (torsionSubgroup ((Fin g → snf.F₂ˣ) ⧸ snf.u_F₂.ker) mul_comm snf.D) :=
    Nat.finite_of_card_ne_zero (htor ▸ pow_ne_zero _ snf.hD_pos.ne')
  let _ := Fintype.ofFinite (torsionSubgroup ((Fin g → snf.F₂ˣ) ⧸ snf.u_F₂.ker) mul_comm snf.D)
  refine (Fintype.bijective_iff_injective_and_card (qRep rep)).mpr ⟨hinj, ?_⟩
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    ← pow_add, ← two_mul, ← Nat.card_eq_fintype_card, htor]

lemma commutator_pairing_formula (u₁ v₁ u₂ v₂ : Fin g → ZMod snf.D) :
    evalChar (w.a.φ (yRep v₂)) (xRep rep u₁ v₁) * (evalChar (w.a.φ (yRep v₁)) (xRep rep u₂ v₂))⁻¹ =
      rep.ζ_u ^ (-(dotProduct (sumVec u₁ v₁) (Matrix.fromBlocks 0 (-rep.Aᵀ) rep.A rep.C *ᵥ sumVec u₂ v₂))) := by
  have hy_phi (v : Fin g → ZMod snf.D) : w.a.φ (yRep v) = ∑ l : Fin g, ((v l).val : ℤ) • w.a.φ (w.b l) := by
    simp only [yRep, w.a.φ_prod, ← zpow_natCast, w.a.φ_zpow]
  have hA (l i : Fin g) : w.a.φ (w.b l) i = rep.A l i := (congrFun (congrFun rep.hA_def l) i).symm
  have heval_sum (u v₁' v₂' : Fin g → ZMod snf.D) :
      evalChar (w.a.φ (yRep v₂')) (xRep rep u v₁') =
        rep.ζ_u ^ (∑ i : Fin g, ((u i).val : ℤ) * ∑ l : Fin g, rep.A l i * ((v₂' l).val : ℤ)) *
          ∏ j : Fin g, ∏ l : Fin g, evalChar (w.a.φ (w.b l)) (rep.r_pt j) ^ (((v₁' j).val : ℤ) * ((v₂' l).val : ℤ)) := by
    have hsplit : evalChar (w.a.φ (yRep v₂')) (xRep rep u v₁') =
        evalChar (w.a.φ (yRep v₂')) (fun i ↦ rep.ζ_u ^ (u i).val) *
          evalChar (w.a.φ (yRep v₂')) (∏ j : Fin g, rep.r_pt j ^ (v₁' j).val) := by
      simp [xRep, evalChar_mul]
    have hA_part : evalChar (w.a.φ (yRep v₂')) (fun i ↦ rep.ζ_u ^ (u i).val) =
        rep.ζ_u ^ (∑ i : Fin g, ((u i).val : ℤ) * ∑ l : Fin g, rep.A l i * ((v₂' l).val : ℤ)) := by
      unfold evalChar
      have hterm (i : Fin g) : (rep.ζ_u ^ (u i).val) ^ w.a.φ (yRep v₂') i =
          rep.ζ_u ^ (((u i).val : ℤ) * ∑ l : Fin g, rep.A l i * ((v₂' l).val : ℤ)) := by
        rw [← zpow_natCast, ← zpow_mul, hy_phi, Finset.sum_apply]
        congr 1; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [hA l i]; ring
      simp_rw [hterm, prod_zpow_eq]
    have hR_part : evalChar (w.a.φ (yRep v₂')) (∏ j : Fin g, rep.r_pt j ^ (v₁' j).val) =
        ∏ j : Fin g, ∏ l : Fin g, evalChar (w.a.φ (w.b l)) (rep.r_pt j) ^ (((v₁' j).val : ℤ) * ((v₂' l).val : ℤ)) := by
      rw [hy_phi, evalChar_sum, Finset.prod_comm]
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      rw [evalChar_zsmul]
      have hprod : evalChar (w.a.φ (w.b l)) (∏ j : Fin g, rep.r_pt j ^ (v₁' j).val) =
          ∏ j : Fin g, evalChar (w.a.φ (w.b l)) (rep.r_pt j) ^ ((v₁' j).val : ℤ) := by
        induction (Finset.univ : Finset (Fin g)) using Finset.induction_on with
        | empty => simp [evalChar_one]
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, evalChar_mul, ih, ← zpow_natCast,
            evalChar_zpow, zpow_natCast]
      rw [hprod, ← Finset.prod_zpow]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [← zpow_mul, mul_comm]
    rw [hsplit, hA_part, hR_part]
  rw [heval_sum u₁ v₁ v₂, heval_sum u₂ v₂ v₁]
  have hprod_comm : (∏ j : Fin g, ∏ l : Fin g,
        evalChar (w.a.φ (w.b l)) (rep.r_pt j) ^ (((v₁ j).val : ℤ) * ((v₂ l).val : ℤ))) *
      (∏ j : Fin g, ∏ l : Fin g,
        evalChar (w.a.φ (w.b l)) (rep.r_pt j) ^ (((v₂ j).val : ℤ) * ((v₁ l).val : ℤ)))⁻¹ =
      rep.ζ_u ^ (-(∑ j : Fin g, ∑ l : Fin g, ((v₁ j).val : ℤ) * rep.C j l * ((v₂ l).val : ℤ))) := by
    conv_lhs => arg 2; arg 1; rw [Finset.prod_comm]
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    simp_rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← zpow_neg]
    have hcomb : ∀ j l : Fin g,
        evalChar (w.a.φ (w.b l)) (rep.r_pt j) ^ (((v₁ j).val : ℤ) * ((v₂ l).val : ℤ)) *
          evalChar (w.a.φ (w.b j)) (rep.r_pt l) ^ (-(((v₂ l).val : ℤ) * ((v₁ j).val : ℤ))) =
        rep.ζ_u ^ (-(((v₁ j).val : ℤ) * rep.C j l * ((v₂ l).val : ℤ))) := fun j l ↦ by
      rw [show -(((v₂ l).val : ℤ) * ((v₁ j).val : ℤ)) = -(((v₁ j).val : ℤ) * ((v₂ l).val : ℤ)) by ring,
        zpow_neg, ← inv_zpow, ← mul_zpow, rep.hC_pair l j, rep.hC_skew j l, ← zpow_mul]
      congr 1; ring
    simp_rw [hcomb, prod_zpow_eq, Finset.sum_neg_distrib]
  rw [show ∀ a b c d : snf.F₂ˣ, (a * b) * (c * d)⁻¹ = (a * c⁻¹) * (b * d⁻¹) from fun _ _ _ _ ↦ by
      rw [mul_inv]; ac_rfl,
    hprod_comm, ← zpow_neg, ← zpow_add, ← zpow_add]
  congr 1
  unfold sumVec
  rw [Matrix.fromBlocks_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
    Matrix.zero_mulVec, zero_add, Matrix.neg_mulVec, Matrix.mulVec, Matrix.transpose_apply,
    Pi.neg_apply, Pi.add_apply, Finset.mul_sum]
  have hswap : ∑ x : Fin g, ∑ i : Fin g, ((u₂ x).val : ℤ) * (rep.A i x * ((v₁ i).val : ℤ)) =
      ∑ a₂ : Fin g, ((v₁ a₂).val : ℤ) * ∑ i : Fin g, rep.A a₂ i * ((u₂ i).val : ℤ) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hswap]; simp only [mul_add, mul_neg, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_assoc]; ring

lemma commutator_eq_one_of_ker (u₁ v₁ u₂ v₂ : Fin g → ZMod snf.D)
    (hker : ∀ i : Fin g ⊕ Fin g,
      (Matrix.fromBlocks 0 (-rep.Aᵀ) rep.A rep.C *ᵥ (fun k ↦ (Sum.elim u₁ v₁ k).val)) i % (snf.D : ℤ) = 0) :
    evalChar (w.a.φ (yRep v₂)) (xRep rep u₁ v₁) * (evalChar (w.a.φ (yRep v₁)) (xRep rep u₂ v₂))⁻¹ = 1 := by
  rw [commutator_pairing_formula]
  let W := Matrix.fromBlocks 0 (-rep.Aᵀ) rep.A rep.C
  have hWT : Wᵀ = -W := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [W, Matrix.transpose_apply, Matrix.neg_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, neg_zero, neg_neg]
    exact rep.hC_skew i j
  have hsum : sumVec u₁ v₁ = fun k ↦ ((Sum.elim u₁ v₁ k).val : ℤ) := by
    ext k; rcases k with k | k <;> rfl
  have hdvd : (snf.D : ℤ) ∣ dotProduct (sumVec u₁ v₁) (W *ᵥ sumVec u₂ v₂) := by
    have hdot : dotProduct (sumVec u₁ v₁) (W *ᵥ sumVec u₂ v₂) = dotProduct (-(W *ᵥ sumVec u₁ v₁)) (sumVec u₂ v₂) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hWT, Matrix.neg_mulVec]
    rw [hdot]
    refine Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_left (dvd_neg.mpr ?_) _
    exact Int.dvd_of_emod_eq_zero (hsum ▸ hker i)
  obtain ⟨m, hm⟩ := hdvd
  rw [hm, zpow_neg, zpow_mul, zpow_natCast, Units.ext_iff, Units.val_inv_eq_inv_val,
    Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, rep.hζ_prim.pow_eq_one, one_zpow, inv_one,
    Units.val_one]

end RepOps
end TorsionPair
end Lib.HilbertModularForms.Geometry.Engine
