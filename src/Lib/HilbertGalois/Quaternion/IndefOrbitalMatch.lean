module

public import Lib.HilbertGalois.Quaternion.GL2EllipticOrbit
public import Lib.HilbertGalois.Quaternion.IndefQuatDefs
import Lib.HilbertGalois.Quaternion.ArchimedeanMatching
import Lib.HilbertGalois.Quaternion.HilbertReciprocity
import Lib.HilbertModularForms.FiniteDim.Bound
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Elliptic conjugacy bijection and archimedean matching for indefinite Shimura curves

Establishes Skolem–Noether conjugacy in division Shimura-curve
quaternion algebras `D`, the bijection between totally imaginary elliptic conjugacy classes of
`GL₂(F)` and elliptic conjugacy classes of `Dˣ(F)`, and the archimedean matching between the 1D
Bergman elliptic orbital factor at `τ₀` times `Tr(indefWeightRep)` and `∏_τ ellOrbital1D`.
-/

@[expose] public section
noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma realEmb_nrd_nonneg_of_ramInfPlace (D : QuatAlg F) {τ : InfinitePlace F}
    (hram : ¬ D.IsSplitAtInfPlace τ) (x : D.Carrier) :
    0 ≤ realEmb τ (D.nrd x) ∧ (realEmb τ (D.nrd x) = 0 → x = 0) := by
  have hle : realEmb τ D.a ≤ 0 ∧ realEmb τ D.b ≤ 0 := by simpa [D.isSplitAtInfPlace_iff τ] using hram
  have ha' : 0 < -realEmb τ D.a := neg_pos.mpr (lt_of_le_of_ne hle.1 ((map_ne_zero _).mpr D.ha))
  have hb' : 0 < -realEmb τ D.b := neg_pos.mpr (lt_of_le_of_ne hle.2 ((map_ne_zero _).mpr D.hb))
  have hab' : 0 < realEmb τ D.a * realEmb τ D.b := mul_pos_of_neg_of_neg (neg_pos.mp ha') (neg_pos.mp hb')
  have hre : realEmb τ (D.nrd x) = (realEmb τ x.re) ^ 2 + (-realEmb τ D.a) * (realEmb τ x.imI) ^ 2 + (-realEmb τ D.b) * (realEmb τ x.imJ) ^ 2 +
      (realEmb τ D.a * realEmb τ D.b) * (realEmb τ x.imK) ^ 2 := by simp [QuatAlg.nrd, quatNrd]; ring
  have t0 := sq_nonneg (realEmb τ x.re); have t1 := mul_nonneg ha'.le (sq_nonneg (realEmb τ x.imI))
  have t2 := mul_nonneg hb'.le (sq_nonneg (realEmb τ x.imJ)); have t3 := mul_nonneg hab'.le (sq_nonneg (realEmb τ x.imK))
  refine ⟨by rw [hre]; positivity, fun h0 ↦ ?_⟩
  rw [hre] at h0; ext <;> apply (realEmb τ).injective <;> simp only [QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero, QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_zero, map_zero] <;>
    [exact sq_eq_zero_iff.mp (by linarith); exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left ha'.ne');
     exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left hb'.ne'); exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left hab'.ne')]

/-- Skolem–Noether conjugacy criterion for non-central elements of a division Shimura-curve
quaternion algebra `D` (`[F : ℚ] ≥ 2`). -/
theorem indef_conj_iff_trd_nrd_eq (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hcurve : D.IsIndefiniteCurveQuat τ₀) (hg : 2 ≤ Module.finrank ℚ F)
    {δ₁ δ₂ : D.Carrierˣ} (hnc₁ : δ₁ ∉ D.centerUnits) :
    (∃ g : D.Carrierˣ, g * δ₁ * g⁻¹ = δ₂) ↔
      D.trd δ₁.val = D.trd δ₂.val ∧ D.nrd δ₁.val = D.nrd δ₂.val := by
  constructor
  · rintro ⟨g, rfl⟩
    have htr_comm (x y : D.Carrier) : D.trd (x * y) = D.trd (y * x) := by simp [QuatAlg.trd, quatTrd]; ring
    exact ⟨by change D.trd δ₁.val = D.trd (g.val * δ₁.val * g.inv); rw [htr_comm (g.val * δ₁.val) g.inv, ← mul_assoc, g.inv_val, one_mul],
      by change D.nrd δ₁.val = D.nrd (g.val * δ₁.val * g.inv); rw [map_mul, map_mul, mul_comm (D.nrd g.val * D.nrd δ₁.val), ← mul_assoc, ← map_mul, g.inv_val, map_one, one_mul]⟩
  · rintro ⟨htr, hnrd⟩
    have hcard : 1 < Fintype.card (InfinitePlace F) := by
      rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
        NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, ← NumberField.IsTotallyReal.finrank]; omega
    have : Nontrivial (InfinitePlace F) := Fintype.one_lt_card_iff_nontrivial.mp hcard
    obtain ⟨τ₁, hτ₁⟩ := exists_ne τ₀
    let T : F := D.trd δ₁.val; let N : F := D.nrd δ₁.val
    have hsq (q : D.Carrier) : q * q = D.trd q • q - D.nrd q • (1 : D.Carrier) := by
      ext <;> simp [QuatAlg.trd, quatTrd, QuatAlg.nrd, quatNrd] <;> ring
    have hinter (y : D.Carrier) : δ₂.val * (y * δ₁.val + δ₂.val * y - T • y) = (y * δ₁.val + δ₂.val * y - T • y) * δ₁.val := by
      have h1 : δ₁.val * δ₁.val = T • δ₁.val - N • (1 : D.Carrier) := hsq δ₁.val
      have h2 : δ₂.val * δ₂.val = T • δ₂.val - N • (1 : D.Carrier) := by rw [hsq, ← htr, ← hnrd]
      calc δ₂.val * (y * δ₁.val + δ₂.val * y - T • y)
          = δ₂.val * y * δ₁.val + (δ₂.val * δ₂.val) * y - T • (δ₂.val * y) := by simp only [mul_add, mul_sub, mul_assoc, Algebra.mul_smul_comm]
        _ = δ₂.val * y * δ₁.val - N • y := by rw [h2, sub_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, one_mul]; abel
        _ = y * (T • δ₁.val - N • (1 : D.Carrier)) + δ₂.val * y * δ₁.val - T • (y * δ₁.val) := by simp only [mul_sub, Algebra.mul_smul_comm, mul_one]; abel
        _ = (y * δ₁.val + δ₂.val * y - T • y) * δ₁.val := by rw [← h1]; simp only [add_mul, sub_mul, mul_assoc, Algebra.smul_mul_assoc]
    have hex : ∃ y : D.Carrier, y * δ₁.val + δ₂.val * y - T • y ≠ 0 := by
      by_contra! hall
      have h1 : δ₂.val = T • (1 : D.Carrier) - δ₁.val := eq_sub_of_add_eq' (by simpa [sub_eq_zero] using hall 1)
      have hcomm (y : D.Carrier) : y * δ₁.val = δ₁.val * y := by
        have := hall y; rw [h1, sub_mul, Algebra.smul_mul_assoc, one_mul] at this; exact sub_eq_zero.mp (by rw [← this]; abel)
      have hi := hcomm ⟨0, 1, 0, 0⟩; have hj := hcomm ⟨0, 0, 1, 0⟩
      have hj0 : δ₁.val.imJ = 0 := by have h := congrArg QuaternionAlgebra.imK hi; simp at h; exact (mul_eq_zero.mp (by linear_combination h : (2 : F) * δ₁.val.imJ = 0)).resolve_left two_ne_zero
      have hk0 : δ₁.val.imK = 0 := by have h := congrArg QuaternionAlgebra.imJ hi; simp at h; exact (mul_eq_zero.mp (by linear_combination h : (2 : F) * D.a * δ₁.val.imK = 0)).resolve_left (mul_ne_zero two_ne_zero D.ha)
      have hi0 : δ₁.val.imI = 0 := by have h := congrArg QuaternionAlgebra.imK hj; simp at h; exact (mul_eq_zero.mp (by linear_combination -h : (2 : F) * δ₁.val.imI = 0)).resolve_left two_ne_zero
      exact hnc₁ ⟨Units.mk0 δ₁.val.re (fun h0 ↦ δ₁.ne_zero (QuaternionAlgebra.ext h0 hi0 hj0 hk0)),
        Units.ext (QuaternionAlgebra.ext rfl hi0.symm hj0.symm hk0.symm)⟩
    obtain ⟨y, hy⟩ := hex; let x : D.Carrier := y * δ₁.val + δ₂.val * y - T • y
    have hnx : D.nrd x ≠ 0 := fun h0 ↦ hy ((realEmb_nrd_nonneg_of_ramInfPlace D (hcurve.2 τ₁ hτ₁) x).2 (by rw [h0, map_zero]))
    let g : D.Carrierˣ := ⟨x, (D.nrd x)⁻¹ • star x,
      by rw [Algebra.mul_smul_comm, show x * star x = (D.nrd x) • 1 by ext <;> simp [QuatAlg.nrd, quatNrd] <;> ring, smul_smul, inv_mul_cancel₀ hnx, one_smul],
      by rw [Algebra.smul_mul_assoc, show star x * x = (D.nrd x) • 1 by ext <;> simp [QuatAlg.nrd, quatNrd] <;> ring, smul_smul, inv_mul_cancel₀ hnx, one_smul]⟩
    refine ⟨g, Units.ext ?_⟩; change g.val * δ₁.val * g.inv = δ₂.val; rw [(hinter y).symm, mul_assoc, g.val_inv, mul_one]

private lemma gl2_conj_iff_trace_det_eq_local {γ₁ γ₂ : GL (Fin 2) F} (hγ₁ : IsTotallyImaginaryElliptic γ₁) :
    (∃ g : GL (Fin 2) F, g * γ₁ * g⁻¹ = γ₂) ↔
      Matrix.trace (γ₁ : Matrix (Fin 2) (Fin 2) F) = Matrix.trace (γ₂ : Matrix (Fin 2) (Fin 2) F) ∧ γ₁.det = γ₂.det := by
  have comp {γ : GL (Fin 2) F} (hγ : IsTotallyImaginaryElliptic γ) :
      ∃ P : GL (Fin 2) F, P⁻¹ * γ * P = Matrix.GeneralLinearGroup.mk''
        !![0, -(γ.det : F); 1, Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)] (by simpa [Matrix.det_fin_two] using γ.det.isUnit) := by
    let M := (γ : Matrix (Fin 2) (Fin 2) F)
    have hc_ne : M 1 0 ≠ 0 := fun hc0 ↦ by
      obtain ⟨τ⟩ := (inferInstance : Nonempty (InfinitePlace F))
      have hsq : (realEmb τ (M 0 0 - M 1 1)) ^ 2 = (realEmb τ (Matrix.trace M)) ^ 2 - 4 * realEmb τ (γ.det : F) := by
        rw [Matrix.trace_fin_two M, show (γ.det : F) = M.det from rfl, Matrix.det_fin_two M, hc0]
        simp only [map_sub, map_add, map_mul, mul_zero, sub_zero]; ring
      linarith [hγ τ, sq_nonneg (realEmb τ (M 0 0 - M 1 1))]
    let P_mat : Matrix (Fin 2) (Fin 2) F := !![1, M 0 0; 0, M 1 0]
    refine ⟨Matrix.GeneralLinearGroup.mk'' P_mat ((by simp [P_mat, Matrix.det_fin_two] : P_mat.det = M 1 0) ▸ isUnit_iff_ne_zero.mpr hc_ne), ?_⟩
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]; apply Units.ext; ext i j
    change (M * P_mat) i j = (P_mat * !![0, -(γ.det : F); 1, Matrix.trace M]) i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, P_mat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, Matrix.trace_fin_two]
    fin_cases i <;> fin_cases j <;> simp [M] <;> ring
  constructor
  · rintro ⟨g, rfl⟩; refine ⟨?_, by simp [map_mul, map_inv, mul_comm]⟩
    change Matrix.trace γ₁.val = Matrix.trace (g.val * γ₁.val * g.inv); rw [Matrix.trace_mul_comm (g.val * γ₁.val) g.inv, ← mul_assoc, g.inv_val, one_mul]
  · rintro ⟨htr, hdet⟩; obtain ⟨P₁, hP₁⟩ := comp hγ₁
    obtain ⟨P₂, hP₂⟩ := comp (fun τ ↦ by rw [← htr, ← hdet]; exact hγ₁ τ : IsTotallyImaginaryElliptic γ₂)
    have hC : P₁⁻¹ * γ₁ * P₁ = P₂⁻¹ * γ₂ * P₂ := by rw [hP₁, hP₂]; exact Units.ext (by simp [htr, hdet])
    exact ⟨P₂ * P₁⁻¹, by calc (P₂ * P₁⁻¹) * γ₁ * (P₂ * P₁⁻¹)⁻¹ = P₂ * (P₁⁻¹ * γ₁ * P₁) * P₂⁻¹ := by group
      _ = P₂ * (P₂⁻¹ * γ₂ * P₂) * P₂⁻¹ := by rw [hC]
      _ = γ₂ := by group⟩

omit [IsTotallyReal F] in
private lemma adelicSplitIso_centerUnitsIn_iff_local (D : QuatAlg F) (e : AdelicSplitIso D)
    (𝔫 : (Ideal (𝓞 F))⁰) (a : Fˣ) :
    D.centerUnitsHom a ∈ D.centerUnitsIn (D.K1Quat e 𝔫) ↔
      Matrix.GeneralLinearGroup.scalar (Fin 2) a ∈ gl2CenterUnitsIn 𝔫 := by
  have heq : e.toMulEquiv (D.diagEmb (D.centerUnitsHom a)) = diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a) := Units.ext <| Matrix.ext fun i j ↦ FiniteAdeleRing.ext F fun v ↦ by
    change ((Matrix.GeneralLinearGroup.map (New.evalAt v) (e.toMulEquiv (D.diagEmb (D.centerUnitsHom a)))).val) i j =
      ((Matrix.GeneralLinearGroup.map (New.evalAt v) (diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a))).val) i j
    rw [e.map_evalAt v (D.diagEmb (D.centerUnitsHom a))]
    have hl : (Units.map (e.localSplit v).toMonoidHom (D.evalAt v (D.diagEmb (D.centerUnitsHom a)))).val = Matrix.scalar (Fin 2) (algebraMap F (New.LocField v) a.val) := by
      change (e.localSplit v) (quatMap (New.evalAt v) (quatMap (algebraMap F (New.𝔸f F)) (algebraMap F D.Carrier a.val))) = _
      rw [show quatMap (New.evalAt v) (quatMap (algebraMap F (New.𝔸f F)) (algebraMap F D.Carrier a.val)) =
        algebraMap (New.LocField v) (D.atFinPlace v) (algebraMap F (New.LocField v) a.val) from
        QuaternionAlgebra.ext (FiniteAdeleRing.algebraMap_apply (𝓞 F) F a.val v) rfl rfl rfl, (e.localSplit v).commutes, Matrix.algebraMap_eq_diagonal]; rfl
    have hr : (Matrix.GeneralLinearGroup.map (New.evalAt v) (diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) a))).val =
        Matrix.scalar (Fin 2) (algebraMap F (New.LocField v) a.val) := Matrix.ext fun i' j' ↦ by
      simp only [diagEmb, Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs <;> [exact FiniteAdeleRing.algebraMap_apply (𝓞 F) F a.val v; exact map_zero (New.evalAt v)]
    rw [hl, hr]
  simp only [QuatAlg.centerUnitsIn, gl2CenterUnitsIn, Subgroup.mem_inf, Subgroup.mem_comap, QuatAlg.K1Quat, MulEquiv.coe_toMonoidHom]
  exact ⟨fun ⟨_, hK⟩ ↦ ⟨⟨a, rfl⟩, by rwa [← heq]⟩, fun ⟨_, hK⟩ ↦ ⟨⟨a, rfl⟩, by rwa [heq]⟩⟩

omit [NumberField F] in
private lemma not_center_of_isIndefElliptic (D : QuatAlg F) (τ₀ : InfinitePlace F)
    {δ : D.Carrierˣ} (hδ : IsIndefElliptic D τ₀ δ) : δ ∉ D.centerUnits := by
  rintro ⟨a, rfl⟩; dsimp [IsIndefElliptic] at hδ
  rw [show D.trd (D.centerUnitsHom a).val = 2 * (a : F) by simp [QuatAlg.centerUnitsHom, QuatAlg.trd, quatTrd],
    show D.nrd (D.centerUnitsHom a).val = (a : F) ^ 2 by simp [QuatAlg.centerUnitsHom, QuatAlg.nrd, quatNrd, sq],
    map_mul, map_ofNat, map_pow] at hδ; linarith [sq_nonneg (realEmb τ₀ (a : F))]

private lemma exists_totallyImaginaryElliptic_of_indef_elliptic (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hcurve : D.IsIndefiniteCurveQuat τ₀) {δ : D.Carrierˣ} (hδ : IsIndefElliptic D τ₀ δ) :
    ∃ γ : GL (Fin 2) F, IsTotallyImaginaryElliptic γ ∧
      Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) = D.trd δ.val ∧ (γ.det : F) = D.nrd δ.val := by
  have hnc := not_center_of_isIndefElliptic D τ₀ hδ
  have hN : D.nrd δ.val ≠ 0 := fun h0 ↦ one_ne_zero (by have h1 := congrArg (fun u : D.Carrierˣ ↦ D.nrd u.val) (mul_inv_cancel δ); simp only [Units.val_mul, Units.val_one, map_mul, map_one, h0, zero_mul] at h1; exact h1.symm)
  let γ : GL (Fin 2) F := Matrix.GeneralLinearGroup.mk'' !![0, -D.nrd δ.val; 1, D.trd δ.val] (by simpa [Matrix.det_fin_two] using isUnit_iff_ne_zero.mpr hN)
  refine ⟨γ, fun τ ↦ ?_, by simp [γ, Matrix.trace_fin_two], by simp [γ, Matrix.det_fin_two]⟩
  rw [show Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F) = D.trd δ.val by simp [γ, Matrix.trace_fin_two], show (γ.det : F) = D.nrd δ.val by simp [γ, Matrix.det_fin_two]]
  by_cases hτ : τ = τ₀
  · subst hτ; exact hδ
  · let x : D.Carrier := ⟨0, δ.val.imI, δ.val.imJ, δ.val.imK⟩
    have hdiff : 4 * realEmb τ (D.nrd δ.val) - (realEmb τ (D.trd δ.val)) ^ 2 = 4 * realEmb τ (D.nrd x) := by
      simp [x, QuatAlg.trd, quatTrd, QuatAlg.nrd, quatNrd, map_ofNat]; ring
    obtain ⟨hnn, hz⟩ := realEmb_nrd_nonneg_of_ramInfPlace D (hcurve.2 τ hτ) x
    refine lt_of_sub_pos (lt_of_le_of_ne (by rw [hdiff]; positivity) (Ne.symm fun h0 ↦ hnc ?_))
    have hx0 := hz (by rw [hdiff] at h0; linarith)
    have himI : δ.val.imI = 0 := congrArg QuaternionAlgebra.imI hx0
    have himJ : δ.val.imJ = 0 := congrArg QuaternionAlgebra.imJ hx0
    have himK : δ.val.imK = 0 := congrArg QuaternionAlgebra.imK hx0
    exact ⟨Units.mk0 δ.val.re (fun h ↦ δ.ne_zero (QuaternionAlgebra.ext h himI himJ himK)),
      Units.ext <| QuaternionAlgebra.ext rfl (by simp [QuatAlg.centerUnitsHom, himI]) (by simp [QuatAlg.centerUnitsHom, himJ]) (by simp [QuatAlg.centerUnitsHom, himK])⟩

omit [NumberField F] [IsTotallyReal F] in
private lemma conjClasses_quot_eq_iff_local {G : Type*} [Group G] (Z : Subgroup G) [Z.Normal] {x₁ x₂ : G} :
    ConjClasses.mk (QuotientGroup.mk x₁ : G ⧸ Z) = ConjClasses.mk (QuotientGroup.mk x₂) ↔
      ∃ (g : G) (z : Z), g * x₁ * g⁻¹ = z.1 * x₂ := by
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]; constructor
  · rintro ⟨gq, hgq⟩; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective gq
    have hq : (g * x₁ * g⁻¹)⁻¹ * x₂ ∈ Z := QuotientGroup.eq.mp (by simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using hgq)
    have h1 := ‹Z.Normal›.conj_mem _ (Z.inv_mem hq) (g * x₁ * g⁻¹); rw [show (g * x₁ * g⁻¹) * ((g * x₁ * g⁻¹)⁻¹ * x₂)⁻¹ * (g * x₁ * g⁻¹)⁻¹ = (g * x₁ * g⁻¹) * x₂⁻¹ by group] at h1; exact ⟨g, ⟨_, h1⟩, by group⟩
  · rintro ⟨g, z, h⟩; exact ⟨QuotientGroup.mk g, by rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, h, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr z.2, one_mul]⟩

omit [Field F] [NumberField F] [NumberField.IsTotallyReal F] in
private lemma conjClasses_mk_out_local {G : Type*} [Monoid G] (c : ConjClasses G) : ConjClasses.mk c.out = c :=
  (ConjClasses.quotient_mk_eq_mk c.out).symm.trans (Quotient.out_eq c)

/-- Bijection between totally imaginary elliptic conjugacy classes in `GL₂(F) / Z_{K₁(𝔫)}` and
elliptic conjugacy classes in `Dˣ(F) / Z_{K₁^D(𝔫)}` for an indefinite Shimura-curve quaternion
algebra `D` split at all finite places (`[F : ℚ] ≥ 2`). -/
theorem indef_elliptic_conjClasses_bijection (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hcurve : D.IsIndefiniteCurveQuat τ₀) (hg : 2 ≤ Module.finrank ℚ F)
    (e : AdelicSplitIso D) (𝔫 : (Ideal (𝓞 F))⁰) :
    ∃ f : {c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) //
        IsTotallyImaginaryElliptic c'.out.out} ≃
      {c : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn (D.K1Quat e 𝔫)) //
        IsIndefElliptic D τ₀ c.out.out},
      ∀ c', ∃ δ : D.Carrierˣ,
        ConjClasses.mk (QuotientGroup.mk δ : D.Carrierˣ ⧸ D.centerUnitsIn (D.K1Quat e 𝔫)) =
          (f c').1 ∧
        D.trd δ.val = Matrix.trace (c'.1.out.out : Matrix (Fin 2) (Fin 2) F) ∧
        D.nrd δ.val = (c'.1.out.out.det : F) := by
  let K := D.K1Quat e 𝔫
  have hfin : D.ramFinPlaces = ∅ := Set.eq_empty_of_forall_notMem fun v hv ↦ hv ⟨e.localSplit v⟩
  have hgl2_sc {γ₁ γ₂ g : GL (Fin 2) F} {a : Fˣ} (h : g * γ₁ * g⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) a * γ₂) :
      Matrix.trace (γ₁ : Matrix (Fin 2) (Fin 2) F) = (a : F) * Matrix.trace (γ₂ : Matrix (Fin 2) (Fin 2) F) ∧ (γ₁.det : F) = (a : F) ^ 2 * (γ₂.det : F) := by
    have htr : Matrix.trace γ₁.val = Matrix.trace (g * γ₁ * g⁻¹).val := by
      change Matrix.trace γ₁.val = Matrix.trace (g.val * γ₁.val * g.inv); rw [Matrix.trace_mul_comm (g.val * γ₁.val) g.inv, ← mul_assoc, g.inv_val, one_mul]
    change Matrix.trace γ₁.val = _ ∧ _; rw [htr, show (γ₁.det : F) = ((g * γ₁ * g⁻¹).det : F) by simp [map_mul, map_inv, mul_comm], h]
    exact ⟨by simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.trace_fin_two, mul_add], by simp [Matrix.GeneralLinearGroup.det_scalar, map_mul, sq]⟩
  have hquat_sc {δ₁ δ₂ g : D.Carrierˣ} {a : Fˣ} (h : g * δ₁ * g⁻¹ = D.centerUnitsHom a * δ₂) :
      D.trd δ₁.val = (a : F) * D.trd δ₂.val ∧ D.nrd δ₁.val = (a : F) ^ 2 * D.nrd δ₂.val := by
    have htr : D.trd δ₁.val = D.trd (g * δ₁ * g⁻¹).val := by change D.trd δ₁.val = D.trd (g.val * δ₁.val * g.inv); rw [show ∀ x y : D.Carrier, D.trd (x * y) = D.trd (y * x) from fun x y ↦ by simp [QuatAlg.trd, quatTrd]; ring, ← mul_assoc, g.inv_val, one_mul]
    have hnrd : D.nrd δ₁.val = D.nrd (g * δ₁ * g⁻¹).val := by change D.nrd δ₁.val = D.nrd (g.val * δ₁.val * g.inv); rw [map_mul, map_mul, mul_comm (D.nrd g.val * D.nrd δ₁.val), ← mul_assoc, ← map_mul, g.inv_val, map_one, one_mul]
    rw [htr, hnrd, h]
    exact ⟨by change D.trd (algebraMap F D.Carrier a.val * δ₂.val) = _; rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; simp [QuatAlg.trd, quatTrd],
      by change D.nrd (algebraMap F D.Carrier a.val * δ₂.val) = _; rw [map_mul, show D.nrd (algebraMap F D.Carrier a.val) = (a : F) ^ 2 by simp [QuatAlg.nrd, quatNrd, sq]]⟩
  have hell_iff {γ₁ γ₂ : GL (Fin 2) F} (h : ConjClasses.mk (QuotientGroup.mk γ₁ : GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) = ConjClasses.mk (QuotientGroup.mk γ₂)) :
      IsTotallyImaginaryElliptic γ₁ ↔ IsTotallyImaginaryElliptic γ₂ := by
    obtain ⟨g, ⟨_, ⟨a, rfl⟩, _⟩, hg⟩ := (conjClasses_quot_eq_iff_local (gl2CenterUnitsIn 𝔫)).mp h; obtain ⟨htr, hdet⟩ := hgl2_sc hg
    have ha0 (τ : InfinitePlace F) : 0 < (realEmb τ (a : F)) ^ 2 := sq_pos_of_ne_zero ((map_ne_zero _).mpr a.ne_zero)
    refine ⟨fun h₁ τ ↦ ?_, fun h₂ τ ↦ ?_⟩
    · have := h₁ τ; rw [htr, hdet, map_mul, map_mul, map_pow, mul_pow] at this; nlinarith [ha0 τ]
    · have := h₂ τ; change (realEmb τ (Matrix.trace γ₁.val)) ^ 2 < 4 * realEmb τ (γ₁.det : F); rw [htr, hdet, map_mul, map_mul, map_pow, mul_pow]; nlinarith [ha0 τ]
  have hindef_iff {δ₁ δ₂ : D.Carrierˣ} (h : ConjClasses.mk (QuotientGroup.mk δ₁ : D.Carrierˣ ⧸ D.centerUnitsIn K) = ConjClasses.mk (QuotientGroup.mk δ₂)) :
      IsIndefElliptic D τ₀ δ₁ ↔ IsIndefElliptic D τ₀ δ₂ := by
    obtain ⟨g, z, hg⟩ := (conjClasses_quot_eq_iff_local (D.centerUnitsIn K)).mp h; obtain ⟨a, ha_eq⟩ := z.2.1; obtain ⟨htr, hnrd⟩ := hquat_sc (by rwa [← ha_eq] at hg)
    have ha0 : 0 < (realEmb τ₀ (a : F)) ^ 2 := sq_pos_of_ne_zero ((map_ne_zero _).mpr a.ne_zero)
    refine ⟨fun h₁ ↦ ?_, fun h₂ ↦ ?_⟩ <;> dsimp [IsIndefElliptic] at * <;> [rw [htr, hnrd, map_mul, map_mul, map_pow, mul_pow] at h₁; rw [htr, hnrd, map_mul, map_mul, map_pow, mul_pow]] <;> nlinarith [ha0]
  let toδ (c' : {c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) // IsTotallyImaginaryElliptic c'.out.out}) :=
    exists_quat_embedding_of_totallyImaginaryElliptic D hfin c'.2
  let toγ (c : {c : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K) // IsIndefElliptic D τ₀ c.out.out}) :=
    exists_totallyImaginaryElliptic_of_indef_elliptic D τ₀ hcurve c.2
  let toFun (c' : {c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) // IsTotallyImaginaryElliptic c'.out.out}) : {c : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K) // IsIndefElliptic D τ₀ c.out.out} :=
    let c : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K) := ConjClasses.mk (QuotientGroup.mk (toδ c').choose)
    ⟨c, (hindef_iff (show ConjClasses.mk (QuotientGroup.mk c.out.out : D.Carrierˣ ⧸ D.centerUnitsIn K) = ConjClasses.mk (QuotientGroup.mk (toδ c').choose) by
      rw [QuotientGroup.out_eq', conjClasses_mk_out_local])).mpr (by dsimp [IsIndefElliptic]; rw [(toδ c').choose_spec.1, (toδ c').choose_spec.2]; exact c'.2 τ₀)⟩
  let invFun (c : {c : ConjClasses (D.Carrierˣ ⧸ D.centerUnitsIn K) // IsIndefElliptic D τ₀ c.out.out}) : {c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) // IsTotallyImaginaryElliptic c'.out.out} :=
    ⟨ConjClasses.mk (QuotientGroup.mk (toγ c).choose : GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫), (hell_iff (by rw [QuotientGroup.out_eq', conjClasses_mk_out_local])).mpr (toγ c).choose_spec.1⟩
  refine ⟨⟨toFun, invFun, fun c' ↦ Subtype.ext ?_, fun c ↦ Subtype.ext ?_⟩,
    fun c' ↦ ⟨(toδ c').choose, rfl, (toδ c').choose_spec.1, (toδ c').choose_spec.2⟩⟩
  · let δ₁ := (toδ c').choose; let γ₂ := (toγ (toFun c')).choose
    obtain ⟨g, z, hg⟩ := (conjClasses_quot_eq_iff_local (D.centerUnitsIn K)).mp (by rw [QuotientGroup.out_eq', conjClasses_mk_out_local] :
      ConjClasses.mk (QuotientGroup.mk (toFun c').1.out.out : D.Carrierˣ ⧸ D.centerUnitsIn K) = ConjClasses.mk (QuotientGroup.mk δ₁))
    obtain ⟨a, ha_eq⟩ := z.2.1; obtain ⟨htr, hnrd⟩ := hquat_sc (by rwa [← ha_eq] at hg)
    have htr_eq : Matrix.trace (γ₂ : Matrix (Fin 2) (Fin 2) F) = Matrix.trace ((Matrix.GeneralLinearGroup.scalar (Fin 2) a * c'.1.out.out : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := by
      rw [(toγ (toFun c')).choose_spec.2.1, htr, (toδ c').choose_spec.1]; simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.trace_fin_two, mul_add]
    have hdet_eq : γ₂.det = (Matrix.GeneralLinearGroup.scalar (Fin 2) a * c'.1.out.out).det := by
      apply Units.ext; rw [(toγ (toFun c')).choose_spec.2.2, hnrd, (toδ c').choose_spec.2]; simp [Matrix.GeneralLinearGroup.det_scalar, map_mul, sq]
    obtain ⟨h, hh⟩ := (gl2_conj_iff_trace_det_eq_local (toγ (toFun c')).choose_spec.1).mpr ⟨htr_eq, hdet_eq⟩
    exact ((conjClasses_quot_eq_iff_local (gl2CenterUnitsIn 𝔫)).mpr ⟨h, ⟨_, (adelicSplitIso_centerUnitsIn_iff_local D e 𝔫 a).mp (ha_eq.symm ▸ z.2)⟩, hh⟩).trans (by rw [QuotientGroup.out_eq', conjClasses_mk_out_local])
  · let γ₁ := (toγ c).choose; let δ₂ := (toδ (invFun c)).choose
    obtain ⟨h, ⟨_, ⟨a, rfl⟩, ha⟩, hh⟩ := (conjClasses_quot_eq_iff_local (gl2CenterUnitsIn 𝔫)).mp (by rw [QuotientGroup.out_eq', conjClasses_mk_out_local] :
      ConjClasses.mk (QuotientGroup.mk (invFun c).1.out.out : GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) = ConjClasses.mk (QuotientGroup.mk γ₁))
    obtain ⟨htr, hdet⟩ := hgl2_sc hh
    have htr_eq : D.trd δ₂.val = D.trd (D.centerUnitsHom a * c.1.out.out).val := by
      rw [(toδ (invFun c)).choose_spec.1, htr, (toγ c).choose_spec.2.1]; change _ = D.trd (algebraMap F D.Carrier a.val * c.1.out.out.val)
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; simp [QuatAlg.trd, quatTrd]
    have hnrd_eq : D.nrd δ₂.val = D.nrd (D.centerUnitsHom a * c.1.out.out).val := by
      rw [(toδ (invFun c)).choose_spec.2, hdet, (toγ c).choose_spec.2.2]; change _ = D.nrd (algebraMap F D.Carrier a.val * c.1.out.out.val)
      rw [map_mul, show D.nrd (algebraMap F D.Carrier a.val) = (a : F) ^ 2 by simp [QuatAlg.nrd, quatNrd, sq]]
    have hδ₂_nc : δ₂ ∉ D.centerUnits := not_center_of_isIndefElliptic D τ₀ (by
      dsimp [IsIndefElliptic]; rw [(toδ (invFun c)).choose_spec.1, (toδ (invFun c)).choose_spec.2]; exact (invFun c).2 τ₀)
    obtain ⟨g, hg⟩ := (indef_conj_iff_trd_nrd_eq D τ₀ hcurve hg hδ₂_nc).mpr ⟨htr_eq, hnrd_eq⟩
    exact ((conjClasses_quot_eq_iff_local (D.centerUnitsIn K)).mpr ⟨g, ⟨_, (adelicSplitIso_centerUnitsIn_iff_local D e 𝔫 a).mpr ⟨⟨a, rfl⟩, ha⟩⟩, hg⟩).trans (by rw [QuotientGroup.out_eq', conjClasses_mk_out_local])

private lemma symMatrix_smul_trace_local (n : ℕ) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (symMatrix n (c • A)) = c ^ n * Matrix.trace (symMatrix n A) := by
  have h1 : symMatrix n (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = c ^ n • 1 := by
    ext i j; have hmon : MvPolynomial.monomial (symExp n j) (1 : ℂ) = MvPolynomial.X (0 : Fin 2) ^ (n - j.1) * MvPolynomial.X 1 ^ j.1 := by
      simp [symExp, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]
    dsimp [symMatrix]; rw [hmon, map_mul, map_pow, map_pow,
      show symLinHom (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (MvPolynomial.X (0 : Fin 2)) = MvPolynomial.C c * MvPolynomial.X 0 by simp [symLinHom],
      show symLinHom (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.C c * MvPolynomial.X 1 by simp [symLinHom],
      mul_pow, mul_pow, show (MvPolynomial.C c ^ (n - j.1) * MvPolynomial.X (0 : Fin 2) ^ (n - j.1)) * (MvPolynomial.C c ^ j.1 * MvPolynomial.X 1 ^ j.1) =
        MvPolynomial.C (c ^ (n - j.1 + j.1)) * (MvPolynomial.X (0 : Fin 2) ^ (n - j.1) * MvPolynomial.X 1 ^ j.1) by rw [pow_add, map_mul, map_pow, map_pow]; ring,
      Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt), ← hmon, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    simp [Matrix.one_apply, show (symExp n j = symExp n i) ↔ i = j from ⟨fun h ↦ Fin.ext (by simpa [symExp] using (congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h).symm), fun h ↦ by subst h; rfl⟩]
  rw [show c • A = (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * A by simp, symMatrix_mul, h1, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]

private lemma exists_conj_diag_fin_two_local (M : Matrix (Fin 2) (Fin 2) ℂ) (l₁ l₂ : ℂ)
    (hne : l₁ ≠ l₂) (htr : Matrix.trace M = l₁ + l₂) (hdet : M.det = l₁ * l₂) :
    ∃ P : GL (Fin 2) ℂ, P.val * M * P.inv = !![l₁, 0; 0, l₂] := by
  set a := M 0 0; set b := M 0 1; set c := M 1 0; set d := M 1 1
  have htr' : a + d = l₁ + l₂ := by simpa [Matrix.trace_fin_two] using htr
  have hdet' : a * d - b * c = l₁ * l₂ := by simpa [Matrix.det_fin_two] using hdet
  have mkConj (Q : Matrix (Fin 2) (Fin 2) ℂ) (hQ : Q.det ≠ 0) (hMQ : M * Q = Q * !![l₁, 0; 0, l₂]) : ∃ P : GL (Fin 2) ℂ, P.val * M * P.inv = !![l₁, 0; 0, l₂] := by
    let g : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mk'' Q (isUnit_iff_ne_zero.mpr hQ)
    exact ⟨g⁻¹, by rw [show (g⁻¹ : GL (Fin 2) ℂ).val = g.inv from rfl, show (g⁻¹ : GL (Fin 2) ℂ).inv = g.val from rfl, mul_assoc, show M * g.val = Q * !![l₁, 0; 0, l₂] from hMQ, ← mul_assoc, show g.inv * Q = 1 from g.inv_val, Matrix.one_mul]⟩
  by_cases hb : b ≠ 0
  · refine mkConj !![b, b; l₁ - a, l₂ - a] (by rw [Matrix.det_fin_two]; simp; rw [show b * (l₂ - a) - b * (l₁ - a) = b * (l₂ - l₁) by ring]; exact mul_ne_zero hb (sub_ne_zero.mpr hne.symm)) ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      [(dsimp [a, b]; ring); (dsimp [a, b]; ring); (dsimp [a, b, c, d]; linear_combination -hdet' + l₁ * htr'); (dsimp [a, b, c, d]; linear_combination -hdet' + l₂ * htr')]
  · push Not at hb
    rcases mul_eq_zero.mp (by rw [hb, zero_mul, sub_zero] at hdet'; linear_combination a * htr' - hdet' : (a - l₁) * (a - l₂) = 0) with ha1 | ha2
    · have ha_eq : a = l₁ := sub_eq_zero.mp ha1; have hd_eq : d = l₂ := by linear_combination htr' - ha_eq
      refine mkConj !![1, 0; c / (l₁ - l₂), 1] (by simp [Matrix.det_fin_two]) (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d, hb, ha_eq, hd_eq]; field_simp [sub_ne_zero.mpr hne]; ring)
    · have ha_eq : a = l₂ := sub_eq_zero.mp ha2; have hd_eq : d = l₁ := by linear_combination htr' - ha_eq
      refine mkConj !![0, 1; 1, c / (l₂ - l₁)] (by simp [Matrix.det_fin_two]) (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d, hb, ha_eq, hd_eq]; field_simp [sub_ne_zero.mpr hne.symm]; ring)

/-- **Indefinite archimedean matching** (odd `[F : ℚ]` forced by `hcurve` + `e : AdelicSplitIso D`):
for `k ≥ 3` and matching totally imaginary elliptic `(δ, γ)`, the `τ₀`-normalized product of
`ellOrbital1D` at `τ₀` and `Tr(D.indefWeightRep τ₀ (parallel k) δ)` equals the full product
`∏_τ (ellOrbital1D k θ_τ + ellOrbital1D k (-θ_τ))`. -/
theorem indef_archimedean_matching (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hcurve : D.IsIndefiniteCurveQuat τ₀) (e : AdelicSplitIso D)
    {k : ℕ} (hk : 3 ≤ k) (δ : D.Carrierˣ) (γ : GL (Fin 2) F)
    (hγ : IsTotallyImaginaryElliptic γ)
    (htr : D.trd δ.val = Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F))
    (hnrd : D.nrd δ.val = (γ.det : F)) :
    (((finIdeleNorm (D.adelicNrd (D.diagEmb δ)) * realEmb τ₀ (D.nrd δ.val)) ^
        (((k : ℝ) - 2) / 2) : ℝ) : ℂ) *
      (ellOrbital1D k (ellAngle γ τ₀) + ellOrbital1D k (-ellAngle γ τ₀)) *
      LinearMap.trace ℂ _ (D.indefWeightRep τ₀ (QuatWeight.parallel k) δ) =
    ∏ τ : InfinitePlace F, (ellOrbital1D k (ellAngle γ τ) + ellOrbital1D k (-ellAngle γ τ)) := by
  let S : Finset (InfinitePlace F) := Finset.univ.erase τ₀
  have heven_S : Even S.card := by
    have hinf : D.ramInfPlaces = (S : Set (InfinitePlace F)) := Set.ext fun τ ↦ by
      simp only [S, QuatAlg.ramInfPlaces, Set.mem_ofPred_eq, Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
      exact ⟨fun h h0 ↦ h (h0 ▸ hcurve.1), fun hne ↦ hcurve.2 τ hne⟩
    have hfin : D.ramFinPlaces = ∅ := Set.eq_empty_of_forall_notMem fun v hv ↦ hv ⟨e.localSplit v⟩
    have hev := D.even_ramPlaces_card; rwa [hinf, hfin, Set.ncard_empty, add_zero, Set.ncard_coe_finset] at hev
  have hdet_pos (τ : InfinitePlace F) : 0 < realEmb τ (γ.det : F) := by nlinarith [hγ τ, sq_nonneg (realEmb τ (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)))]
  have hsin_ne (τ : InfinitePlace F) : Real.sin (ellAngle γ τ) ≠ 0 := by
    dsimp only [ellAngle]; set t := realEmb τ (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)); set d := realEmb τ (γ.det : F)
    have hlt1 : (t / (2 * Real.sqrt d)) ^ 2 < 1 := by
      rw [div_pow, div_lt_one (sq_pos_of_pos (mul_pos two_pos (Real.sqrt_pos.mpr (hdet_pos τ)))), mul_pow, Real.sq_sqrt (hdet_pos τ).le]; linarith [hγ τ]
    rw [Real.sin_arccos]; exact (Real.sqrt_pos.mpr (by linarith)).ne'
  have htrace_rep : LinearMap.trace ℂ _ (D.indefWeightRep τ₀ (QuatWeight.parallel k) δ) =
      ∏ τ ∈ S, Matrix.trace (symMatrix (k - 2) (D.toGL2Complex τ δ).val) := by
    let ι := ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin ((QuatWeight.parallel k).k τ.1 - 2 + 1)
    let M : Matrix ι ι ℂ := fun idx idx' ↦ ∏ τ, symMatrix (k - 2) (D.toGL2Complex τ.1 δ).val (idx τ) (idx' τ)
    have hrep : D.indefWeightRep τ₀ (QuatWeight.parallel k) δ = Matrix.mulVecLin M := LinearMap.ext fun v ↦ funext fun idx ↦ by
      simp only [QuatAlg.indefWeightRep, QuatAlg.weightRepOn, QuatWeight.parallel, zpow_zero, Finset.prod_const_one, one_mul]; rfl
    rw [hrep, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι)]
    have hdiag (idx : ι) : (Matrix.mulVecLin M) ((Pi.basisFun ℂ ι) idx) idx = M idx idx := by simp [Pi.basisFun_apply, Matrix.mulVec_single]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_repr, hdiag, M]
    rw [← Fintype.prod_sum fun (τ : {τ : InfinitePlace F // τ ≠ τ₀}) (i : Fin ((QuatWeight.parallel k).k τ.1 - 2 + 1)) ↦ symMatrix (k - 2) (D.toGL2Complex τ.1 δ).val i i,
      ← Finset.prod_coe_sort S]
    exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun τ ↦ by simp [S]) _ _ fun _ ↦ rfl
  have hplace (τ : InfinitePlace F) : Matrix.trace (symMatrix (k - 2) (D.toGL2Complex τ δ).val) =
      ((Real.sqrt (realEmb τ (γ.det : F)) ^ (k - 2) : ℝ) : ℂ) * Matrix.trace (symMatrix (k - 2) !![Complex.exp (Complex.I * (ellAngle γ τ : ℂ)), 0; 0, Complex.exp (-Complex.I * (ellAngle γ τ : ℂ))]) := by
    set d := realEmb τ (γ.det : F); set t := realEmb τ (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)); set r := Real.sqrt d; set θ := ellAngle γ τ
    have hd_pos : 0 < d := hdet_pos τ; have hr_pos : 0 < r := Real.sqrt_pos.mpr hd_pos
    have hcos : Real.cos θ = t / (2 * r) := by
      dsimp only [θ, ellAngle, t, r, d]; have hsq : t ^ 2 < (2 * r) ^ 2 := by rw [mul_pow, Real.sq_sqrt hd_pos.le]; linarith [hγ τ]
      have habs : |t / (2 * r)| < 1 := by rw [abs_div, abs_of_pos (mul_pos two_pos hr_pos), div_lt_one (mul_pos two_pos hr_pos)]; exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq (mul_pos two_pos hr_pos).le)
      exact Real.cos_arccos (abs_lt.mp habs).1.le (abs_lt.mp habs).2.le
    let α₁ : ℂ := Complex.exp (Complex.I * (θ : ℂ)); let α₂ : ℂ := Complex.exp (-Complex.I * (θ : ℂ))
    let l₁ : ℂ := (r : ℂ) * α₁; let l₂ : ℂ := (r : ℂ) * α₂
    have hne : l₁ ≠ l₂ := fun heq ↦ by
      have him := congrArg Complex.im (sub_eq_zero.mpr (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne') heq))
      rw [show α₁ = Complex.exp ((θ : ℂ) * Complex.I) from by dsimp [α₁]; ring_nf, show α₂ = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) from by dsimp [α₂]; push_cast; ring_nf, Complex.exp_mul_I, Complex.exp_mul_I] at him
      simp [Complex.sin_neg] at him; exact hsin_ne τ him
    let s : ℂ := (IsAlgClosed.exists_pow_nat_eq (τ.embedding D.a) two_pos).choose
    have hs2 : s ^ 2 = τ.embedding D.a := (IsAlgClosed.exists_pow_nat_eq (τ.embedding D.a) two_pos).choose_spec
    have hM_eq : (D.toGL2Complex τ δ).val = !![τ.embedding δ.val.re + s * τ.embedding δ.val.imI, τ.embedding D.b * (τ.embedding δ.val.imJ + s * τ.embedding δ.val.imK);
      τ.embedding δ.val.imJ - s * τ.embedding δ.val.imK, τ.embedding δ.val.re - s * τ.embedding δ.val.imI] := rfl
    have hM_tr : Matrix.trace (D.toGL2Complex τ δ).val = l₁ + l₂ := by
      have hq_tr : Matrix.trace (D.toGL2Complex τ δ).val = τ.embedding (D.trd δ.val) := by rw [hM_eq, Matrix.trace_fin_two]; simp [QuatAlg.trd, quatTrd, LinearMap.coe_mk, AddHom.coe_mk, map_mul, map_ofNat]; ring
      have hsum : α₁ + α₂ = 2 * (Real.cos θ : ℂ) := by
        rw [show α₁ = Complex.exp ((θ : ℂ) * Complex.I) from by dsimp [α₁]; ring_nf, show α₂ = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) from by dsimp [α₂]; push_cast; ring_nf, Complex.exp_mul_I, Complex.exp_mul_I]
        simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
      rw [hq_tr, htr, show τ.embedding (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)) = (t : ℂ) from by dsimp [t, realEmb]; rw [InfinitePlace.embedding_of_isReal_apply],
        show l₁ + l₂ = (r : ℂ) * (α₁ + α₂) from (mul_add _ _ _).symm, hsum, hcos]; push_cast; field_simp [hr_pos.ne']
    have hM_det : (D.toGL2Complex τ δ).val.det = l₁ * l₂ := by
      have hq_det : (D.toGL2Complex τ δ).val.det = τ.embedding (D.nrd δ.val) := by
        rw [hM_eq, Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, QuatAlg.nrd, quatNrd,
          MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, map_add, map_sub, map_mul, map_neg, map_zero]
        ring_nf; rw [hs2]; ring
      have hmul : α₁ * α₂ = 1 := by dsimp [α₁, α₂]; rw [← Complex.exp_add, show Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 by ring, Complex.exp_zero]
      rw [hq_det, hnrd, show τ.embedding (γ.det : F) = (d : ℂ) from by dsimp [d, realEmb]; rw [InfinitePlace.embedding_of_isReal_apply],
        show l₁ * l₂ = (r : ℂ) ^ 2 * (α₁ * α₂) from by dsimp [l₁, l₂]; ring, hmul, mul_one, ← Complex.ofReal_pow, Real.sq_sqrt hd_pos.le]
    obtain ⟨P, hP⟩ := exists_conj_diag_fin_two_local (D.toGL2Complex τ δ).val l₁ l₂ hne hM_tr hM_det
    rw [← trace_symMatrix_conj (k - 2) (D.toGL2Complex τ δ).val P, hP, show !![l₁, 0; 0, l₂] = (r : ℂ) • !![α₁, 0; 0, α₂] by ext i j; fin_cases i <;> fin_cases j <;> simp [l₁, l₂], symMatrix_smul_trace_local, Complex.ofReal_pow]
  have hr_prod : (realEmb τ₀ (D.nrd δ.val)) ^ (((k : ℝ) - 2) / 2) * ∏ τ ∈ S, (Real.sqrt (realEmb τ (γ.det : F)) ^ (k - 2) : ℝ) = |(Algebra.norm ℚ (γ.det : F) : ℝ)| ^ (((k : ℝ) - 2) / 2) := by
    have hnorm_pos : 0 < (Algebra.norm ℚ (γ.det : F) : ℝ) := by rw [← prod_realEmb_eq_norm]; exact Finset.prod_pos fun τ _ ↦ hdet_pos τ
    simp_rw [fun τ ↦ show Real.sqrt (realEmb τ (γ.det : F)) ^ (k - 2) = (realEmb τ (γ.det : F)) ^ (((k : ℝ) - 2) / 2) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)) (k - 2), ← Real.rpow_mul (hdet_pos τ).le, Nat.cast_sub (by omega), Nat.cast_ofNat]; congr 1; ring, hnrd]
    rw [Finset.mul_prod_erase Finset.univ (fun τ ↦ (realEmb τ (γ.det : F)) ^ (((k : ℝ) - 2) / 2)) (Finset.mem_univ τ₀), ← prod_rpow_eq Finset.univ _ (fun τ _ ↦ (hdet_pos τ).le), prod_realEmb_eq_norm, abs_of_pos hnorm_pos]
  have hfin_norm : finIdeleNorm (D.adelicNrd (D.diagEmb δ)) = |(Algebra.norm ℚ (γ.det : F) : ℝ)|⁻¹ :=
    (show D.adelicNrd (D.diagEmb δ) = New.principalIdele γ.det from Units.ext <| by
      change quatNrd (quatMap (algebraMap F (New.𝔸f F)) δ.val) = algebraMap F (New.𝔸f F) (γ.det : F)
      rw [show quatNrd (quatMap (algebraMap F (New.𝔸f F)) δ.val) = algebraMap F (New.𝔸f F) (D.nrd δ.val) by simp [quatNrd, quatMap], hnrd]) ▸ eq_inv_of_mul_eq_one_left (finIdeleNorm_principal_mul_norm γ.det)
  rw [htrace_rep]; simp_rw [hplace]
  rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, Real.mul_rpow (finIdeleNorm_pos _).le (hnrd ▸ (hdet_pos τ₀).le), Complex.ofReal_mul]
  set A := (((finIdeleNorm (D.adelicNrd (D.diagEmb δ))) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) * (((realEmb τ₀ (D.nrd δ.val)) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ)
  set E₀ := ellOrbital1D k (ellAngle γ τ₀) + ellOrbital1D k (-ellAngle γ τ₀); set R := ((∏ τ ∈ S, Real.sqrt (realEmb τ (γ.det : F)) ^ (k - 2) : ℝ) : ℂ)
  set C := ∏ τ ∈ S, Matrix.trace (symMatrix (k - 2) !![Complex.exp (Complex.I * (ellAngle γ τ : ℂ)), 0; 0, Complex.exp (-Complex.I * (ellAngle γ τ : ℂ))])
  have hcancel : A * R = 1 := by
    rw [show A * R = (((finIdeleNorm (D.adelicNrd (D.diagEmb δ))) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) * ((((realEmb τ₀ (D.nrd δ.val)) ^ (((k : ℝ) - 2) / 2) * ∏ τ ∈ S, (Real.sqrt (realEmb τ (γ.det : F)) ^ (k - 2) : ℝ)) : ℝ) : ℂ) by dsimp [A, R]; push_cast; ring,
      hr_prod, hfin_norm, ← Complex.ofReal_mul, ← Real.mul_rpow (inv_nonneg.mpr (abs_nonneg _)) (abs_nonneg _), inv_mul_cancel₀ (abs_ne_zero.mpr (Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr γ.det.ne_zero))), Real.one_rpow, Complex.ofReal_one]
  rw [show A * E₀ * (R * C) = (A * R) * (E₀ * C) by ring, hcancel, one_mul, show C = ∏ τ ∈ S, (ellOrbital1D k (ellAngle γ τ) + ellOrbital1D k (-ellAngle γ τ)) from (prod_ellOrbital1D_even_sign heven_S hk (ellAngle γ) fun τ _ ↦ hsin_ne τ).symm]
  exact Finset.mul_prod_erase Finset.univ (fun τ ↦ ellOrbital1D k (ellAngle γ τ) + ellOrbital1D k (-ellAngle γ τ)) (Finset.mem_univ τ₀)

end Lib.HilbertGalois
