module

public import Lib.BrumerStark.DyadicRibet.FormalMatricesHelper2
import Lib.BrumerStark.DyadicRibet.FormalMatricesHelper6
import Lib.BrumerStark.DyadicRibet.RelationMatrix

/-!
# Helper 7 for `FormalMatrices`: Proofs of Lemma 7.7 and Specialization of `e_form`

Assembles `lemma77_eForm_mem_borelFixed_poly` from the row/column inductions in Helper 6, and
proves `specHom_eForm_helper` (`π(e_form) = -det(D)`).

Lemma 7.7 is split into three steps: a determinant comparison for two abstract ring maps out of
`R_poly` (`lemma77_map_eForm_eq`), its instance for `z ↦ z ⊗ 1` and the coaction modulo the
extension of `J'` (`coactHom_eForm_sub_mem_map_idealJ'`), and the general fact that an element
which the coaction moves only within a subcomodule has an invariant class in the quotient
(`quotient_mk_mem_borelFixed`).
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.FormalMatricesHelper

section FixedClassInQuotient

/-- If the coaction moves `e` only within a `B`-subcomodule `N`, that is `ρ(e) = e ⊗ 1 + n` with
`n` in the image of `N ⊗ O(B)`, then the class of `e` is `B`-invariant in `M / N`: the quotient
coaction is `ρ` followed by `M ⊗ O(B) → (M / N) ⊗ O(B)`, which kills `n`. -/
theorem quotient_mk_mem_borelFixed {R : Type} [CommRing R] {M : RationalGL2.BMod R}
    (N : BSubcomodule R M) (e : M) (t : N.toSubmodule ⊗[R] RationalGL2.OB R)
    (ht : TauCeti.Comodule.coact (R := R) (C := RationalGL2.OB R) (M := M) e =
      e ⊗ₜ[R] (1 : RationalGL2.OB R) +
        TensorProduct.map N.toSubmodule.subtype LinearMap.id t) :
    (Submodule.Quotient.mk e : bQuotientObj R N) ∈
      RationalGL2.borelFixed R (bQuotientObj R N) := by
  have hzero : N.toSubmodule.mkQ ∘ₗ N.toSubmodule.subtype = 0 :=
    LinearMap.ext fun n ↦ (Submodule.Quotient.mk_eq_zero _).mpr n.2
  have hcoact : N.quotientCoact (Submodule.Quotient.mk e) =
      Submodule.Quotient.mk e ⊗ₜ[R] (1 : RationalGL2.OB R) := by
    rw [N.quotientCoact_mk, ht, map_add, TensorProduct.map_tmul, LinearMap.id_apply,
      Submodule.mkQ_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp, hzero,
      LinearMap.comp_id, TensorProduct.map_zero_left, LinearMap.zero_apply, add_zero]
  exact (TauCeti.Comodule.mem_fixedSubcomodule (M := bQuotientObj R N)).mpr hcoact

end FixedClassInQuotient

section Lemma77

variable (sh : MatrixShape) (R₀ : Type) [CommRing R₀]
variable (nu : Fin sh.r → R₀)
variable (coeff : Fin (sh.k + sh.s) → Fin sh.r → R₀)
variable (x : ((v : Fin sh.s) × Fin (sh.m v)) → R₀)

/-- **Determinant comparison behind Lemma 7.7.** Let `π₁ π₂` be ring maps out of `R_poly` that
agree on scalars, where `π₁` kills `J'` and `π₂` differs from `π₁` on the matrix entries by the
unipotent shear `a ↦ a - u b`, `d ↦ d + u b`, `b' ↦ b' + u b`. Then `π₁` and `π₂` agree on
`e_form = det D' - det D`: the matrix `D` only involves scalars, and `π₂(D')` is obtained from
`π₁(D')` by the row and column replacements of `lemma77_step1` and `lemma77_step2`, which do not
change the determinant. -/
theorem lemma77_map_eForm_eq {S : Type} [CommRing S] (π₁ π₂ : hRPoly sh R₀ →+* S) (u : S)
    (hπ₁_J' : ∀ z ∈ hIdealJ' sh R₀ nu coeff x, π₁ z = 0)
    (hπ_ofR0 : ∀ c : R₀, π₂ (hOfR0 sh R₀ c) = π₁ (hOfR0 sh R₀ c))
    (hπ₂_fA : ∀ i : Fin sh.r, π₂ (hFA sh R₀ i) = π₁ (hFA sh R₀ i) - u * π₁ (hFB sh R₀ i))
    (hπ₂_fD : ∀ i : Fin sh.r, π₂ (hFD sh R₀ i) = π₁ (hFD sh R₀ i) + u * π₁ (hFB sh R₀ i))
    (hπ₂_fB' : ∀ p : Σ v : Fin sh.s, Fin (sh.m v),
      π₂ (hFB' sh R₀ x p) = π₁ (hFB' sh R₀ x p) + u * π₁ (hFB sh R₀ (sh.colL p))) :
    π₂ (hEForm sh R₀ nu coeff x) = π₁ (hEForm sh R₀ nu coeff x) := by
  classical
  have hD'_eq : ((hMatD'Form sh R₀ nu coeff x).map π₂).det =
      ((hMatD'Form sh R₀ nu coeff x).map π₁).det := by
    have h1 := lemma77_step1 sh R₀ nu coeff x π₁ π₂ u
      hπ₁_J' hπ_ofR0 hπ₂_fA hπ₂_fD (sh.k + sh.s) le_rfl
    have h2 := lemma77_step2 sh R₀ nu coeff x π₁ π₂ u
      hπ₁_J' hπ_ofR0 hπ₂_fA hπ₂_fD hπ₂_fB' sh.s le_rfl
    have hu : (fun u0 : Fin (sh.k + sh.s) ↦ decide (u0.1 < sh.k + sh.s)) = fun _ ↦ true := by
      ext u0; simp [u0.isLt]
    have hv : (fun v : Fin sh.s ↦ decide (v.1 < sh.s)) = fun _ ↦ true := by
      ext v; simp [v.isLt]
    rw [← lemma77_hE_tt sh R₀ nu coeff x π₁ π₂, ← hv, h2, ← hu, h1]
  simp only [hEForm, map_sub, RingHom.map_det, RingHom.mapMatrix_apply]
  rw [hD'_eq, lemma77_hD_eq sh R₀ nu coeff π₁ π₂ hπ_ofR0]

variable (R : Type) [CommRing R] [Algebra R R₀]

/-- The `B`-coaction moves `e_form` only within the extension of `J'` to `R_poly ⊗ O(B)`.

Modulo that extended ideal, `z ↦ z ⊗ 1` and the coaction are two ring maps out of `R_poly` related
by the unipotent shear with `u = 1 ⊗ u_B`, so they agree on `e_form` by
`lemma77_map_eForm_eq`. -/
theorem coactHom_eForm_sub_mem_map_idealJ' :
    coactHom sh R₀ R (hEForm sh R₀ nu coeff x) -
        hEForm sh R₀ nu coeff x ⊗ₜ[R] (1 : RationalGL2.OB R) ∈
      (hIdealJ' sh R₀ nu coeff x).map
        (Algebra.TensorProduct.includeLeft :
          hRPoly sh R₀ →ₐ[R] hRPoly sh R₀ ⊗[R] RationalGL2.OB R) := by
  set J'T : Ideal (hRPoly sh R₀ ⊗[R] RationalGL2.OB R) :=
    (hIdealJ' sh R₀ nu coeff x).map
      (Algebra.TensorProduct.includeLeft :
        hRPoly sh R₀ →ₐ[R] hRPoly sh R₀ ⊗[R] RationalGL2.OB R)
  obtain ⟨π₁, hπ₁⟩ : ∃ π₁ : hRPoly sh R₀ →+* (hRPoly sh R₀ ⊗[R] RationalGL2.OB R) ⧸ J'T,
      ∀ z, π₁ z = Ideal.Quotient.mk J'T (z ⊗ₜ[R] 1) :=
    ⟨(Ideal.Quotient.mk J'T).comp Algebra.TensorProduct.includeLeftRingHom, fun _ ↦ rfl⟩
  obtain ⟨π₂, hπ₂⟩ : ∃ π₂ : hRPoly sh R₀ →+* (hRPoly sh R₀ ⊗[R] RationalGL2.OB R) ⧸ J'T,
      ∀ z, π₂ z = Ideal.Quotient.mk J'T (coactHom sh R₀ R z) :=
    ⟨(Ideal.Quotient.mk J'T).comp (coactHom sh R₀ R), fun _ ↦ rfl⟩
  have hshear (b : hRPoly sh R₀) : Ideal.Quotient.mk J'T (b ⊗ₜ[R] uBorel R) =
      Ideal.Quotient.mk J'T (1 ⊗ₜ[R] uBorel R) * π₁ b := by
    rw [hπ₁, ← RingHom.map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have key := lemma77_map_eForm_eq sh R₀ nu coeff x π₁ π₂
    (Ideal.Quotient.mk J'T (1 ⊗ₜ[R] uBorel R))
    (fun z hz ↦ by
      rw [hπ₁]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hz))
    (fun c ↦ by rw [hπ₂, hπ₁, coactHom_ofR0])
    (fun i ↦ by rw [hπ₂, coactHom_fA, RingHom.map_sub, hshear, hπ₁ (hFA sh R₀ i)])
    (fun i ↦ by rw [hπ₂, coactHom_fD, RingHom.map_add, hshear, hπ₁ (hFD sh R₀ i)])
    (fun p ↦ by rw [hπ₂, coactHom_fB', RingHom.map_add, hshear, hπ₁ (hFB' sh R₀ x p)])
  rw [hπ₁, hπ₂] at key
  rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_sub, key, sub_self]

/-- `J'` as a `B`-subcomodule of `R_poly`, over a general base ring `R`. -/
def hSubcomoduleJ' : BSubcomodule R (RationalGL2.rPolyBMod R R₀ sh.r sh.B0) :=
  mkBSubcomodule R ((hIdealJ' sh R₀ nu coeff x).restrictScalars R)
    (idealJ'_isBSubcomodule_poly sh R₀ nu coeff x R)

/-- **BS2 Lemma 7.7** over a general base ring: `e_form mod J'` is `B`-invariant in
`R_poly / J'`. -/
theorem lemma77_eForm_mem_borelFixed_poly :
    (Submodule.Quotient.mk (hEForm sh R₀ nu coeff x) :
        bQuotientObj R (hSubcomoduleJ' sh R₀ nu coeff x R)) ∈
      RationalGL2.borelFixed R (bQuotientObj R (hSubcomoduleJ' sh R₀ nu coeff x R)) := by
  have hmem := coactHom_eForm_sub_mem_map_idealJ' sh R₀ nu coeff x R
  rw [← Submodule.restrictScalars_mem R, Ideal.map_includeLeft_eq, LinearMap.mem_range] at hmem
  obtain ⟨t, ht⟩ := hmem
  have hcoact : coactHom sh R₀ R (hEForm sh R₀ nu coeff x) =
      hEForm sh R₀ nu coeff x ⊗ₜ[R] (1 : RationalGL2.OB R) +
        LinearMap.rTensor (RationalGL2.OB R)
          ((hIdealJ' sh R₀ nu coeff x).restrictScalars R).subtype t :=
    eq_add_of_sub_eq' ht.symm
  exact quotient_mk_mem_borelFixed (hSubcomoduleJ' sh R₀ nu coeff x R)
    (hEForm sh R₀ nu coeff x) t hcoact

end Lemma77

theorem specHom_eForm_helper {S : RibetInput} (hM0 : S.M S.v₀ = 1) (A : AugRelData S)
    (R₀ : Type) [CommRing R₀]
    (nu : Fin A.shape.r → R₀)
    (coeff : Fin (A.shape.k + A.shape.s) → Fin A.shape.r → R₀)
    (x : ((v : Fin A.shape.s) × Fin (A.shape.m v)) → R₀)
    (π : hRPoly A.shape R₀ →+* FractionRing S.𝕋)
    (hπ_nu : ∀ i, π (hFNu A.shape R₀ nu i) = algebraMap S.𝕋 (FractionRing S.𝕋) (A.nu i))
    (hπ_coeff : ∀ u l, π (hFCoeff A.shape R₀ coeff u l) =
      algebraMap S.𝕋 (FractionRing S.𝕋) (A.coeff u l))
    (hπ_x : ∀ p, π (hFX A.shape R₀ x p) = algebraMap S.𝕋 (FractionRing S.𝕋) (A.xVal p))
    (hπ_rho : ∀ i, (hFRho A.shape R₀ i).map π = A.rhoMat i) :
    π (hEForm A.shape R₀ nu coeff x) = algebraMap S.𝕋 (FractionRing S.𝕋) (-A.matD.det) := by
  rw [hEForm, ringHom_map_sub, RingHom.map_det, RingHom.map_det]
  have hD' : (hMatD'Form A.shape R₀ nu coeff x).map π = A.matD' := by
    ext rIdx cIdx
    simp only [Matrix.map_apply, hMatD'Form, AugRelData.matD', Matrix.of_apply]
    cases A.shape.rowColEquiv.symm rIdx with
    | inl u =>
      cases cIdx with
      | inl l =>
        dsimp only
        cases A.shape.rowKind u with
        | none => exact hπ_coeff u l
        | some ij =>
          rcases ij with ⟨i, j⟩
          dsimp only
          have hA : π (hFA A.shape R₀ i) = A.rhoMat i 0 0 :=
            congrFun (congrFun (hπ_rho i) 0) 0
          have hD : π (hFD A.shape R₀ j) = A.rhoMat j 1 1 :=
            congrFun (congrFun (hπ_rho j) 1) 1
          simp only [ringHom_map_sub π, apply_ite π, ringHom_map_add π, map_zero,
            hπ_coeff, hπ_nu, hA, hD]
      | inr v => simp
    | inr y =>
      cases y with
      | inl τ =>
        cases cIdx with
        | inl l => by_cases hl : l = A.shape.colB0 τ <;> simp [hl]
        | inr v => simp
      | inr p =>
        cases cIdx with
        | inl l => by_cases hl : l = A.shape.colL p <;> simp [hl]
        | inr v =>
          by_cases hv : v = p.1
          · simp only [hv, ↓reduceIte, hFB', ringHom_map_sub π]
            have hA : π (hFA A.shape R₀ (A.shape.colL p)) = A.rhoMat (A.shape.colL p) 0 0 :=
              congrFun (congrFun (hπ_rho (A.shape.colL p)) 0) 0
            simp [hπ_x, hA]
          · simp [hv]
  have hD : (hMatDForm A.shape R₀ nu coeff).map π =
      A.matD.map (algebraMap S.𝕋 (FractionRing S.𝕋)) := by
    ext rIdx cIdx
    simp only [Matrix.map_apply, hMatDForm, AugRelData.matD, Matrix.of_apply]
    cases A.shape.rowColEquiv.symm rIdx with
    | inl u =>
      cases cIdx with
      | inl l => simp [hπ_coeff]
      | inr v => simp
    | inr y =>
      cases y with
      | inl τ =>
        cases cIdx with
        | inl l => by_cases hl : l = A.shape.colB0 τ <;> simp [hl]
        | inr v => simp
      | inr p =>
        cases cIdx with
        | inl l => by_cases hl : l = A.shape.colL p <;> simp [hl]
        | inr v =>
          by_cases hv : v = p.1 <;> simp [hv, hπ_nu]
  change (π.mapMatrix (hMatD'Form A.shape R₀ nu coeff x)).det -
      (π.mapMatrix (hMatDForm A.shape R₀ nu coeff)).det = _
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hD', lemma74_det_matD'_eq_zero S hM0 A, hD]
  rw [← RingHom.mapMatrix_apply (algebraMap S.𝕋 (FractionRing S.𝕋)) A.matD,
    ← RingHom.map_det (algebraMap S.𝕋 (FractionRing S.𝕋)) A.matD, zero_sub, map_neg]

end Lib.BrumerStark.DyadicRibet.FormalMatricesHelper
