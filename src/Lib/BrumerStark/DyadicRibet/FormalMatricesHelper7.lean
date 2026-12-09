module

public import Lib.BrumerStark.DyadicRibet.FormalMatricesHelper2
import Lib.BrumerStark.DyadicRibet.FormalMatricesHelper6
import Lib.BrumerStark.DyadicRibet.RelationMatrix

/-!
# Helper 7 for `FormalMatrices`: Proofs of Lemma 7.7 and Specialization of `e_form`

Assembles `lemma77_eForm_mem_borelFixed_poly` from the row/column inductions in Helper 6, and
proves `specHom_eForm_helper` (`π(e_form) = -det(D)`).
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.FormalMatricesHelper

theorem lemma77_eForm_mem_borelFixed_poly (sh : MatrixShape) (R₀ : Type) [CommRing R₀]
    (nu : Fin sh.r → R₀) (coeff : Fin (sh.k + sh.s) → Fin sh.r → R₀)
    (x : ((v : Fin sh.s) × Fin (sh.m v)) → R₀) (R : Type) [CommRing R] [Algebra R R₀] :
    let M := RationalGL2.rPolyBMod R R₀ sh.r sh.B0
    let N' : BSubcomodule R M :=
      mkBSubcomodule R ((hIdealJ' sh R₀ nu coeff x).restrictScalars R)
        (idealJ'_isBSubcomodule_poly sh R₀ nu coeff x R)
    let e₀ : M := hEForm sh R₀ nu coeff x
    (Submodule.Quotient.mk e₀ : bQuotientObj R N') ∈
      RationalGL2.borelFixed R (bQuotientObj R N') := by
  classical
  intro M N' e₀
  let q₀ : bQuotientObj R N' := (Submodule.Quotient.mk e₀ : bQuotientObj R N')
  change q₀ ∈ TauCeti.Comodule.fixedSubcomodule R (RationalGL2.OB R) (bQuotientObj R N')
  rw [TauCeti.Comodule.mem_fixedSubcomodule]
  let I' : Submodule R (hRPoly sh R₀) := (hIdealJ' sh R₀ nu coeff x).restrictScalars R
  change N'.quotientCoact (Submodule.Quotient.mk e₀) =
    (Submodule.Quotient.mk (hEForm sh R₀ nu coeff x) : hRPoly sh R₀ ⧸ I') ⊗ₜ[R]
      (1 : RationalGL2.OB R)
  rw [N'.quotientCoact_mk]
  let φ : hRPoly sh R₀ ⊗[R] RationalGL2.OB R →ₗ[R]
      (hRPoly sh R₀ ⧸ I') ⊗[R] RationalGL2.OB R :=
    TensorProduct.map I'.mkQ (LinearMap.id : RationalGL2.OB R →ₗ[R] RationalGL2.OB R)
  have hdiff : φ (coactHom sh R₀ R (hEForm sh R₀ nu coeff x) -
      hEForm sh R₀ nu coeff x ⊗ₜ[R] (1 : RationalGL2.OB R)) = 0 := by
    let J'T : Ideal (hRPoly sh R₀ ⊗[R] RationalGL2.OB R) :=
      Ideal.span (Algebra.TensorProduct.includeLeftRingHom (R := R) (B := RationalGL2.OB R) ''
        (hIdealJ' sh R₀ nu coeff x : Set (hRPoly sh R₀)))
    have hker : ∀ z ∈ J'T, φ z = 0 := by
      intro z hz
      refine Submodule.span_induction ?_ (map_zero φ)
        (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero]) ?_ hz
      · rintro _ ⟨a, ha, rfl⟩
        change φ (a ⊗ₜ[R] 1) = 0
        rw [TensorProduct.map_tmul, LinearMap.id_apply, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero I').mpr ha, TensorProduct.zero_tmul]
      · intro g y _ hy
        change φ (g * y) = 0
        induction g using TensorProduct.inductionOn with
        | add a b ha hb => rw [add_mul, map_add, ha, hb, add_zero]
        | tmul a b =>
          let mulQ : (hRPoly sh R₀ ⧸ I') →ₗ[R] (hRPoly sh R₀ ⧸ I') :=
            I'.liftQ
              { toFun := fun w : hRPoly sh R₀ ↦ I'.mkQ (a * w)
                map_add' := fun u v ↦ by
                  change Submodule.Quotient.mk (a * (u + v)) = _
                  rw [mul_add]; rfl
                map_smul' := fun r u ↦ by
                  change Submodule.Quotient.mk (a * (r • u)) = r • Submodule.Quotient.mk (a * u)
                  rw [mul_smul_comm]; rfl }
              (fun w hw ↦ by
                change Submodule.Quotient.mk (a * w) = 0
                exact (Submodule.Quotient.mk_eq_zero I').mpr (Ideal.mul_mem_left _ a hw))
          have hact : ∀ t : hRPoly sh R₀ ⊗[R] RationalGL2.OB R,
              φ ((a ⊗ₜ[R] b) * t) =
                TensorProduct.map mulQ (LinearMap.mulLeft R b) (φ t) := by
            intro t
            induction t using TensorProduct.inductionOn with
            | add u v hu hv => rw [mul_add, map_add, map_add, map_add, hu, hv]
            | tmul u c =>
              simp only [φ, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
                LinearMap.id_apply, LinearMap.mulLeft_apply, Submodule.mkQ_apply]
              rfl
          rw [hact, hy, map_zero]
    apply hker
    rw [← Ideal.Quotient.eq_zero_iff_mem, ringHom_map_sub]
    let S := (hRPoly sh R₀ ⊗[R] RationalGL2.OB R) ⧸ J'T
    let qS : hRPoly sh R₀ ⊗[R] RationalGL2.OB R →+* S := Ideal.Quotient.mk J'T
    let π₁ : hRPoly sh R₀ →+* S :=
      qS.comp (Algebra.TensorProduct.includeLeftRingHom (R := R) (B := RationalGL2.OB R))
    let π₂ : hRPoly sh R₀ →+* S := qS.comp (coactHom sh R₀ R)
    have hπ₁_J' : ∀ z ∈ hIdealJ' sh R₀ nu coeff x, π₁ z = 0 := fun z hz ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨z, hz, rfl⟩)
    have hπ_ofR0 (c : R₀) : π₂ (hOfR0 sh R₀ c) = π₁ (hOfR0 sh R₀ c) := by
      change qS (coactHom sh R₀ R (hOfR0 sh R₀ c)) = qS (hOfR0 sh R₀ c ⊗ₜ[R] 1)
      rw [coactHom_ofR0]
    let u : S := qS ((1 : hRPoly sh R₀) ⊗ₜ[R] uBorel R)
    have hπ₂_fA (i : Fin sh.r) : π₂ (hFA sh R₀ i) = π₁ (hFA sh R₀ i) - u * π₁ (hFB sh R₀ i) := by
      change qS (coactHom sh R₀ R (hFA sh R₀ i)) = _
      rw [coactHom_fA, ringHom_map_sub qS]
      congr 1
      change qS (hFB sh R₀ i ⊗ₜ[R] uBorel R) = u * π₁ (hFB sh R₀ i)
      rw [← mul_one (hFB sh R₀ i), ← one_mul (uBorel R), ← Algebra.TensorProduct.tmul_mul_tmul,
        ringHom_map_mul qS, mul_comm, mul_one (hFB sh R₀ i)]
      rfl
    have hπ₂_fD (i : Fin sh.r) : π₂ (hFD sh R₀ i) = π₁ (hFD sh R₀ i) + u * π₁ (hFB sh R₀ i) := by
      change qS (coactHom sh R₀ R (hFD sh R₀ i)) = _
      rw [coactHom_fD, ringHom_map_add qS]
      congr 1
      change qS (hFB sh R₀ i ⊗ₜ[R] uBorel R) = u * π₁ (hFB sh R₀ i)
      rw [← mul_one (hFB sh R₀ i), ← one_mul (uBorel R), ← Algebra.TensorProduct.tmul_mul_tmul,
        ringHom_map_mul qS, mul_comm, mul_one (hFB sh R₀ i)]
      rfl
    have hπ₂_fB' (p : Σ v : Fin sh.s, Fin (sh.m v)) :
        π₂ (hFB' sh R₀ x p) = π₁ (hFB' sh R₀ x p) + u * π₁ (hFB sh R₀ (sh.colL p)) := by
      change qS (coactHom sh R₀ R (hFB' sh R₀ x p)) = _
      rw [coactHom_fB', ringHom_map_add qS]
      congr 1
      change qS (hFB sh R₀ (sh.colL p) ⊗ₜ[R] uBorel R) = u * π₁ (hFB sh R₀ (sh.colL p))
      rw [← mul_one (hFB sh R₀ (sh.colL p)), ← one_mul (uBorel R),
        ← Algebra.TensorProduct.tmul_mul_tmul, ringHom_map_mul qS, mul_comm,
        mul_one (hFB sh R₀ (sh.colL p))]
      rfl
    have hD_eq := lemma77_hD_eq sh R₀ nu coeff π₁ π₂ hπ_ofR0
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
    change π₂ (hEForm sh R₀ nu coeff x) - π₁ (hEForm sh R₀ nu coeff x) = 0
    rw [hEForm, ringHom_map_sub π₂, ringHom_map_sub π₁,
      RingHom.map_det π₂, RingHom.map_det π₁,
      RingHom.map_det π₂, RingHom.map_det π₁]
    change ((hMatD'Form sh R₀ nu coeff x).map π₂).det - ((hMatDForm sh R₀ nu coeff).map π₂).det -
      (((hMatD'Form sh R₀ nu coeff x).map π₁).det - ((hMatDForm sh R₀ nu coeff).map π₁).det) = 0
    rw [hD'_eq, hD_eq, sub_self]
  have hgoal : φ (coactHom sh R₀ R (hEForm sh R₀ nu coeff x)) =
      (Submodule.Quotient.mk (hEForm sh R₀ nu coeff x) : hRPoly sh R₀ ⧸ I') ⊗ₜ[R]
        (1 : RationalGL2.OB R) := by
    rw [← sub_eq_zero]
    have h2 : φ (hEForm sh R₀ nu coeff x ⊗ₜ[R] (1 : RationalGL2.OB R)) =
        (Submodule.Quotient.mk (hEForm sh R₀ nu coeff x) : hRPoly sh R₀ ⧸ I') ⊗ₜ[R]
          (1 : RationalGL2.OB R) := rfl
    rw [← h2, ← map_sub, hdiff]
  exact hgoal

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
