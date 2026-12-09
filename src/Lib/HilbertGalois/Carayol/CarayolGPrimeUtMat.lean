module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeLocalMat
public import Lib.HilbertGalois.Carayol.CarayolSimilNormOne

/-!
# Local Matrix Cover & Norm-1 Representatives for `G'` `U_t`/`U_t⁻`

Provides:
* `repUtMat`, `carayolSimilUtElem`, `carayolSimilUtRep`, `carayolSimilUtRep_localMatrix_step`: norm-1
  adelic `U_t`/`U_t⁻` generator and `(ResField v₁ × ResField v₁)` representatives.
* `utMat_cover`: pro-`p` Iwahori conjugation covering for arbitrary `M ∈ GL₂(F_{v₁})` reducing to
  pro-`p` Iwahori up to units.
-/

@[expose] public section

noncomputable section

open Complex NumberField DoubleCoset Matrix Valued UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F]

section PowAndLocalHelpers

def localResSec (v : New.FinPlace F) : New.ResField v → New.LocInt v :=
  Function.surjInv IsLocalRing.residue_surjective

lemma residue_localResSec (v : New.FinPlace F) (r : New.ResField v) :
    IsLocalRing.residue (New.LocInt v) (localResSec v r) = r :=
  Function.surjInv_eq IsLocalRing.residue_surjective r

lemma localResSec_eq_of_val_sub_lt_one {v : New.FinPlace F} {r₁ r₂ : New.ResField v}
    (h : Valued.v ((localResSec v r₂ : New.LocField v) - localResSec v r₁) < 1) : r₁ = r₂ := by
  have h0 : IsLocalRing.residue (New.LocInt v) (localResSec v r₂ - localResSec v r₁) = 0 :=
    New.residue_eq_zero_iff_valuation_lt_one.mpr (by simpa using h)
  rw [map_sub, residue_localResSec, residue_localResSec, sub_eq_zero] at h0; exact h0.symm

lemma localResSec_sub_mul_lt_one {v : New.FinPlace F} (c e : New.LocInt v)
    (he : Valued.v e.val = 1) :
    ∃ r : New.ResField v, Valued.v (c.val - (localResSec v r : New.LocField v) * e.val) < 1 := by
  have he0 : e.val ≠ 0 := fun h ↦ by simp [h] at he
  have hce : Valued.v (c.val * e.val⁻¹) ≤ 1 := by
    rw [map_mul, map_inv₀, he, inv_one, mul_one]; exact New.mem_LocInt.mp c.prop
  let r := IsLocalRing.residue (New.LocInt v) ⟨c.val * e.val⁻¹, hce⟩
  have hlt := New.residue_eq_zero_iff_valuation_lt_one.mp (by
    simp [r, RingHom.map_sub, residue_localResSec] :
    IsLocalRing.residue (New.LocInt v) (⟨c.val * e.val⁻¹, hce⟩ - localResSec v r) = 0)
  exact ⟨r, by
    rw [show c.val - (localResSec v r : New.LocField v) * e.val =
      (c.val * e.val⁻¹ - localResSec v r) * e.val by field_simp [he0], map_mul, he, mul_one]
    exact hlt⟩

def localUpperUniGL {R : Type*} [CommRing R] (b : R) : GL (Fin 2) R :=
  ⟨!![1, b; 0, 1], !![1, -b; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

def localLowerUniGL {R : Type*} [CommRing R] (b : R) : GL (Fin 2) R :=
  ⟨!![1, 0; b, 1], !![1, 0; -b, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private lemma diagGL2_inv {R : Type*} [CommRing R] (a b : Rˣ) :
    (TauCeti.diagGL ![a, b])⁻¹ = TauCeti.diagGL ![a⁻¹, b⁻¹] :=
  (eq_inv_of_mul_eq_one_right (Units.ext <| by
    refine Matrix.ext fun i j ↦ ?_; rw [Units.val_mul]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])).symm
lemma v_unif_lt_one (v : New.FinPlace F) : Valued.v (New.uniformizer v).val < 1 := by
  rw [New.v_uniformizer, ← WithZero.exp_zero, WithZero.exp_lt_exp]; decide

lemma val_unit_of_sub_lt_one_loc {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀] {e : K} (he : Valued.v (e - 1) < 1) :
    Valued.v e = 1 :=
  le_antisymm (by rw [show e = 1 + (e - 1) by ring]; exact Valued.v.map_add_le (by rw [map_one]) he.le) <|
    not_lt.mp fun hlt ↦ by
      have h1 : Valued.v (1 : K) < 1 := by
        rw [show (1 : K) = e - (e - 1) by ring]; exact Valued.v.map_sub_lt hlt he
      rw [map_one] at h1; exact lt_irrefl _ h1

lemma proIwahori_iff_local {K : Type*} [Field K]
    [Valued K (WithZero (Multiplicative ℤ))] (M : GL (Fin 2) K) :
    M ∈ New.proIwahori ↔ (∀ i j, Valued.v (M.val i j) ≤ 1) ∧
      Valued.v (M.val 1 0) < 1 ∧ Valued.v (M.val 0 0 - 1) < 1 ∧ Valued.v (M.val 1 1 - 1) < 1 := by
  rw [New.mem_proIwahori]; constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2 1 0 (by decide), h3 0, h3 1⟩
  · rintro ⟨h1, h10, h00, h11⟩
    exact ⟨h1, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢; exact h10,
      fun i ↦ by fin_cases i <;> assumption⟩

lemma localResSec_pair_inj {v : New.FinPlace F} (isDual : Bool)
    {p₁ p₂ : New.ResField v × New.ResField v}
    (hle : let ϖ := (New.uniformizer v).val
           let b := fun p : New.ResField v × New.ResField v ↦
             (localResSec v p.1 : New.LocField v) + ϖ * (localResSec v p.2 : New.LocField v)
           if isDual then Valued.v (ϖ⁻¹ * (b p₂ - b p₁)) < 1
           else Valued.v (ϖ⁻¹ * ϖ⁻¹ * (b p₂ - b p₁)) ≤ 1) : p₁ = p₂ := by
  let ϖ := New.uniformizer v
  let d₁ : New.LocField v := (localResSec v p₂.1 : New.LocField v) - localResSec v p₁.1
  let d₂ : New.LocField v := (localResSec v p₂.2 : New.LocField v) - localResSec v p₁.2
  have hlt_y : Valued.v (ϖ.val⁻¹ * (d₁ + ϖ.val * d₂)) < 1 := by
    have hdiff : d₁ + ϖ.val * d₂ =
        ((localResSec v p₂.1 : New.LocField v) + ϖ.val * (localResSec v p₂.2 : New.LocField v)) -
          ((localResSec v p₁.1 : New.LocField v) + ϖ.val * (localResSec v p₁.2 : New.LocField v)) := by
      dsimp [d₁, d₂]; ring
    rw [hdiff]
    cases isDual
    · exact New.v_uniformizer_inv_mul_le_one_iff.mp <| by simpa [ϖ, mul_assoc] using hle
    · simpa [ϖ] using hle
  have hlt_sum : Valued.v (d₁ + ϖ.val * d₂) < 1 := by
    rw [show d₁ + ϖ.val * d₂ = ϖ.val * (ϖ.val⁻¹ * (d₁ + ϖ.val * d₂)) by field_simp [ϖ.ne_zero],
      map_mul]
    exact mul_lt_one_of_lt_of_le (v_unif_lt_one v) hlt_y.le
  have h1 : p₁.1 = p₂.1 := localResSec_eq_of_val_sub_lt_one <| by
    have hd2 : Valued.v (ϖ.val * d₂) < 1 := by
      rw [map_mul]; exact mul_lt_one_of_lt_of_le (v_unif_lt_one v)
        (Valued.v.map_sub_le (localResSec v p₂.2).prop (localResSec v p₁.2).prop)
    simpa [d₁, d₂] using Valued.v.map_sub_lt hlt_sum hd2
  exact Prod.ext h1 (localResSec_eq_of_val_sub_lt_one <| by
    rw [show d₁ = 0 by simp [d₁, h1], zero_add] at hlt_y; simpa [d₂, ϖ.ne_zero] using hlt_y)

end PowAndLocalHelpers

section UtDefsAndCover

/-- Local `GL₂(F_{v₁})` representative matrix for `U_t` (`isDual = false`) or `U_t⁻` (`isDual = true`). -/
def repUtMat (v₁ : New.FinPlace F) (isDual : Bool) (p : New.ResField v₁ × New.ResField v₁) :
    GL (Fin 2) (New.LocField v₁) :=
  let ϖ := New.uniformizer v₁
  let b : New.LocField v₁ :=
    (localResSec v₁ p.1 : New.LocField v₁) + ϖ.val * (localResSec v₁ p.2 : New.LocField v₁)
  if isDual then localLowerUniGL (ϖ.val * b) * TauCeti.diagGL ![ϖ⁻¹, ϖ]
  else localUpperUniGL b * TauCeti.diagGL ![ϖ, ϖ⁻¹]

lemma repUtMat_det (v₁ : New.FinPlace F) (isDual : Bool)
    (p : New.ResField v₁ × New.ResField v₁) : (repUtMat v₁ isDual p).val.det = 1 := by
  rw [repUtMat]; cases isDual
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [Units.val_mul, Matrix.det_mul]
    simp [localUpperUniGL, Matrix.det_fin_two]
  · simp only [↓reduceIte]; rw [Units.val_mul, Matrix.det_mul]
    simp [localLowerUniGL, Matrix.det_fin_two]

lemma diagUt_det (v₁ : New.FinPlace F) (isDual : Bool) :
    (let ϖ := New.uniformizer v₁
     if isDual then TauCeti.diagGL ![ϖ⁻¹, ϖ] else TauCeti.diagGL ![ϖ, ϖ⁻¹]).val.det = 1 := by
  cases isDual <;> simp

lemma singleQuatUnit_mem_normOne (D : QuatAlg F) (v₁ : New.FinPlace F)
    (φ₁ : D.atFinPlace v₁ ≃ₐ[New.LocField v₁] Matrix (Fin 2) (Fin 2) (New.LocField v₁))
    {M : GL (Fin 2) (New.LocField v₁)} (hdet : M.val.det = 1) :
    D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom M) ∈ carayolQuatNormOne D := by
  rw [mem_carayolQuatNormOne_iff]; intro u
  rcases eq_or_ne u v₁ with rfl | hu
  · have hev : (D.evalAt u (D.singleQuatUnit u (Units.map φ₁.symm.toMonoidHom M))).val =
        φ₁.symm M.val :=
      QuaternionAlgebra.ext (by change (1 + New.singleAdele u _) u = _; simp)
        (by change New.singleAdele u _ u = _; simp)
        (by change New.singleAdele u _ u = _; simp) (by change New.singleAdele u _ u = _; simp)
    rw [hev, quatNrd_phi_symm_eq_det, hdet]
  · have hev : (D.evalAt u (D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom M))).val = 1 :=
      QuaternionAlgebra.ext (by change (1 + New.singleAdele v₁ _) u = 1; simp [hu])
        (by change New.singleAdele v₁ _ u = 0; simp [hu])
        (by change New.singleAdele v₁ _ u = 0; simp [hu]) (by change New.singleAdele v₁ _ u = 0; simp [hu])
    rw [hev, map_one]

section CMUtDefs

variable [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- `G'(𝔸_f)` norm-1 `U_t` (`isDual = false`) or `U_t⁻` (`isDual = true`) Hecke generator at `w₁`. -/
def carayolSimilUtElem {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F))) (isDual : Bool) :
    carayolSimilAdelic D d :=
  let v₁ := w₁.below F; let ϖ := New.uniformizer v₁
  let M_ut := if isDual then TauCeti.diagGL ![ϖ⁻¹, ϖ] else TauCeti.diagGL ![ϖ, ϖ⁻¹]
  carayolD1ToSimil d ⟨D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom M_ut),
    singleQuatUnit_mem_normOne D v₁ φ₁ (diagUt_det v₁ isDual)⟩

/-- `G'(𝔸_f)` norm-1 coset representative for `U_t` (`isDual = false`) or `U_t⁻` (`isDual = true`). -/
def carayolSimilUtRep {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F))) (isDual : Bool)
    (p : New.ResField (w₁.below F) × New.ResField (w₁.below F)) : carayolSimilAdelic D d :=
  carayolD1ToSimil d ⟨D.singleQuatUnit (w₁.below F) (Units.map φ₁.symm.toMonoidHom (repUtMat _ isDual p)),
    singleQuatUnit_mem_normOne D _ φ₁ (repUtMat_det _ isDual p)⟩

lemma carayolSimilLocalMatrixAt_d1_single {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (M : GL (Fin 2) (New.LocField (w₁.below F))) (hdet : M.val.det = 1) :
    carayolSimilLocalMatrixAt w₁ φ₁
        (carayolD1ToSimil d ⟨D.singleQuatUnit (w₁.below F) (Units.map φ₁.symm.toMonoidHom M),
          singleQuatUnit_mem_normOne D (w₁.below F) φ₁ hdet⟩) =
      GeneralLinearGroup.map (carayolLocFieldIncl d w₁) M := by
  let v₁ := w₁.below F
  apply Units.ext
  change carayolLocalAlgHomAt w₁ φ₁ (carayolEvalAtE D (cmCompositum F d) w₁
      (carayolQuatInclRing D (cmCompositum F d)
        (D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom M)).val)) =
    M.val.map (carayolLocFieldIncl d w₁)
  have hev : (D.evalAt v₁ (D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom M))).val =
      φ₁.symm M.val :=
    QuaternionAlgebra.ext (by change (1 + New.singleAdele v₁ _) v₁ = _; simp)
      (by change New.singleAdele v₁ _ v₁ = _; simp)
      (by change New.singleAdele v₁ _ v₁ = _; simp) (by change New.singleAdele v₁ _ v₁ = _; simp)
  have hloc : carayolEvalAtE D (cmCompositum F d) w₁ (carayolQuatInclRing D (cmCompositum F d)
      (D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom M)).val) =
      carayolLocalQuatIncl D d w₁ (φ₁.symm M.val) := by
    rw [← hev]; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      exact New.adeleMap_apply (algebraMap F (cmCompositum F d)) rfl _
  rw [hloc, carayolLocalAlgHomAt_localQuatIncl, φ₁.apply_symm_apply]

lemma carayolSimilUtRep_localMatrix_step {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d)) (hstar₁ : star w₁ ≠ w₁)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (isDual : Bool) (p : New.ResField (w₁.below F) × New.ResField (w₁.below F)) :
    ∃ P₁ P₂ : GL (Fin 2) (New.LocField w₁), P₁ ∈ New.proIwahori ∧ P₂ ∈ New.proIwahori ∧
      carayolSimilLocalMatrixAt w₁ φ₁ (carayolSimilUtRep w₁ φ₁ isDual p) =
        P₁ * (let u_ϖ := Units.map (carayolLocFieldIncl d w₁).toMonoidHom (New.uniformizer (w₁.below F))
              if isDual then TauCeti.diagGL ![u_ϖ⁻¹, u_ϖ] else TauCeti.diagGL ![u_ϖ, u_ϖ⁻¹]) * P₂ := by
  let v₁ := w₁.below F; let ϖ := New.uniformizer v₁; let incl := carayolLocFieldIncl d w₁
  let b : New.LocField v₁ :=
    (localResSec v₁ p.1 : New.LocField v₁) + ϖ.val * (localResSec v₁ p.2 : New.LocField v₁)
  have hvb : Valued.v (incl b) ≤ 1 := by
    rw [v_carayolLocFieldIncl_of_isSplit hstar₁]
    exact Valued.v.map_add_le (localResSec v₁ p.1).prop
      (by rw [map_mul]; exact mul_le_one' (v_unif_lt_one v₁).le (localResSec v₁ p.2).prop)
  have hvwb : Valued.v (incl ϖ.val) * Valued.v (incl b) < 1 := by
    rw [← Valued.v.map_mul, ← incl.map_mul, v_carayolLocFieldIncl_of_isSplit hstar₁, map_mul]
    exact mul_lt_one_of_lt_of_le (v_unif_lt_one v₁) ((v_carayolLocFieldIncl_of_isSplit hstar₁ b).symm.trans_le hvb)
  refine ⟨if isDual then localLowerUniGL (incl (ϖ.val * b)) else localUpperUniGL (incl b), 1, ?_,
    New.proIwahori.one_mem, ?_⟩
  · cases isDual
    · exact New.mem_proIwahori.mpr ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [localUpperUniGL, hvb],
        fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [localUpperUniGL] at hij ⊢,
        fun i ↦ by fin_cases i <;> simp [localUpperUniGL]⟩
    · exact New.mem_proIwahori.mpr
        ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> [simp [localLowerUniGL]; simp [localLowerUniGL];
            exact (by simp [localLowerUniGL]; exact hvwb.le); simp [localLowerUniGL]],
        fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [localLowerUniGL] at hij ⊢; exact hvwb,
        fun i ↦ by fin_cases i <;> simp [localLowerUniGL]⟩
  · rw [carayolSimilUtRep, carayolSimilLocalMatrixAt_d1_single _ _ _ (repUtMat_det _ _ _), mul_one]
    apply Units.ext; cases isDual <;>
      · simp only [repUtMat, Units.val_mul, localUpperUniGL, localLowerUniGL]
        refine Matrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, incl, b]; rfl

end CMUtDefs

lemma utMat_cover {v₁ : New.FinPlace F} (isDual : Bool)
    {M : GL (Fin 2) (New.LocField v₁)} (hM_int : ∀ i j, Valued.v (M.val i j) ≤ 1)
    (hM_10 : Valued.v (M.val 1 0) < 1) (hM_00 : Valued.v (M.val 0 0) = 1)
    (hM_11 : Valued.v (M.val 1 1) = 1) :
    ∃ p : New.ResField v₁ × New.ResField v₁,
      let ϖ := New.uniformizer v₁
      let M_ut := if isDual then TauCeti.diagGL ![ϖ⁻¹, ϖ] else TauCeti.diagGL ![ϖ, ϖ⁻¹]
      (repUtMat v₁ isDual p)⁻¹ * M * M_ut * M⁻¹ ∈ New.proIwahori := by
  let ϖ := New.uniformizer v₁
  have hdet_v : Valued.v M.val.det = 1 := by
    have h0011 : Valued.v (M.val 0 0 * M.val 1 1) = 1 := by rw [map_mul, hM_00, hM_11, mul_one]
    have h0110 : Valued.v (M.val 0 1 * M.val 1 0) < 1 := by
      rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le hM_10 (hM_int 0 1)
    rw [Matrix.det_fin_two]
    exact le_antisymm (Valued.v.map_sub_le h0011.le h0110.le) <| not_lt.mp fun hlt ↦ by
      have : Valued.v (M.val 0 0 * M.val 1 1) < 1 := by
        rw [show M.val 0 0 * M.val 1 1 = (M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0) +
          M.val 0 1 * M.val 1 0 by ring]; exact Valued.v.map_add_lt hlt h0110
      exact this.ne h0011
  have hdet_ne : M.val.det ≠ 0 := fun h0 ↦ by simp [h0] at hdet_v
  have hdet_inv : Valued.v M.val.det⁻¹ = 1 := by rw [map_inv₀, hdet_v, inv_one]
  let Minv_mat : Matrix (Fin 2) (Fin 2) (New.LocField v₁) :=
    M.val.det⁻¹ • !![M.val 1 1, -M.val 0 1; -M.val 1 0, M.val 0 0]
  have hMinv : (M⁻¹ : GL (Fin 2) (New.LocField v₁)).val = Minv_mat := by
    have hmul : M.val * Minv_mat = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [Minv_mat, Matrix.mul_apply, Fin.sum_univ_two]
      · trans M.val.det⁻¹ * M.val.det; · rw [Matrix.det_fin_two]; ring
        exact inv_mul_cancel₀ hdet_ne
      · ring
      · ring
      · trans M.val.det⁻¹ * M.val.det; · rw [Matrix.det_fin_two]; ring
        exact inv_mul_cancel₀ hdet_ne
    have h1 := congrArg ((M⁻¹ : GL (Fin 2) _).val * ·) hmul
    simpa [← mul_assoc, ← Units.val_mul] using h1.symm
  have hmul_lt {a b : New.LocField v₁} (ha : Valued.v a ≤ 1) (hb : Valued.v b < 1) :
      Valued.v (a * b) < 1 := by rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le hb ha
  have hmul_le {a b : New.LocField v₁} (ha : Valued.v a ≤ 1) (hb : Valued.v b ≤ 1) :
      Valued.v (a * b) ≤ 1 := by rw [map_mul]; exact mul_le_one' ha hb
  cases isDual
  · obtain ⟨r₀, hr₀⟩ := localResSec_sub_mul_lt_one
      ⟨M.val 0 1, New.mem_LocInt.mpr (hM_int 0 1)⟩ ⟨M.val 1 1, New.mem_LocInt.mpr (hM_int 1 1)⟩ hM_11
    let y₀ : New.LocField v₁ := ϖ.val⁻¹ * (M.val 0 1 - (localResSec v₁ r₀ : New.LocField v₁) * M.val 1 1)
    have hy₀ : Valued.v y₀ ≤ 1 := New.v_uniformizer_inv_mul_le_one_iff.mpr hr₀
    obtain ⟨r₁, hr₁⟩ := localResSec_sub_mul_lt_one
      ⟨y₀, New.mem_LocInt.mpr hy₀⟩ ⟨M.val 1 1, New.mem_LocInt.mpr (hM_int 1 1)⟩ hM_11
    refine ⟨(r₀, r₁), ?_⟩
    let b : New.LocField v₁ :=
      (localResSec v₁ r₀ : New.LocField v₁) + ϖ.val * (localResSec v₁ r₁ : New.LocField v₁)
    let A01 : New.LocField v₁ := ϖ.val⁻¹ * ϖ.val⁻¹ * (M.val 0 1 - b * M.val 1 1)
    have hb_le : Valued.v b ≤ 1 := Valued.v.map_add_le (localResSec v₁ r₀).prop
      (hmul_le (v_unif_lt_one v₁).le (localResSec v₁ r₁).prop)
    have hA01_eq : A01 = ϖ.val⁻¹ * (y₀ - (localResSec v₁ r₁ : New.LocField v₁) * M.val 1 1) := by
      dsimp [A01, y₀, b]; field_simp [ϖ.ne_zero]; ring
    have hA01_le : Valued.v A01 ≤ 1 := hA01_eq ▸ New.v_uniformizer_inv_mul_le_one_iff.mpr hr₁
    let U := (repUtMat v₁ false (r₀, r₁))⁻¹ * M * TauCeti.diagGL ![ϖ, ϖ⁻¹] * M⁻¹
    have hA : ((repUtMat v₁ false (r₀, r₁))⁻¹ * M * TauCeti.diagGL ![ϖ, ϖ⁻¹]).val =
        !![M.val 0 0 - b * M.val 1 0, A01; ϖ.val * ϖ.val * M.val 1 0, M.val 1 1] := by
      refine Matrix.ext fun i j ↦ ?_
      rw [repUtMat]; simp only [Bool.false_eq_true, ↓reduceIte, _root_.mul_inv_rev,
        diagGL2_inv, Units.val_mul, localUpperUniGL]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, b, A01] <;> field_simp [ϖ.ne_zero] <;> ring
    have hU00 : U.val 0 0 - 1 = M.val.det⁻¹ * ((M.val 0 1 - b * M.val 1 1 - A01) * M.val 1 0) := by
      rw [Units.val_mul, hA, hMinv]; simp [Minv_mat, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hdet_ne]; rw [Matrix.det_fin_two]; simp [A01]; field_simp [ϖ.ne_zero]; ring
    have hU11 : U.val 1 1 - 1 = M.val.det⁻¹ * ((1 - ϖ.val * ϖ.val) * M.val 0 1 * M.val 1 0) := by
      rw [Units.val_mul, hA, hMinv]; simp [Minv_mat, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hdet_ne]; rw [Matrix.det_fin_two]; ring
    have hU10 : U.val 1 0 = M.val.det⁻¹ * ((ϖ.val * ϖ.val - 1) * M.val 1 0 * M.val 1 1) := by
      rw [Units.val_mul, hA, hMinv]; simp [Minv_mat, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hU01 : U.val 0 1 = M.val.det⁻¹ * (-(M.val 0 0 - b * M.val 1 0) * M.val 0 1 + A01 * M.val 0 0) := by
      rw [Units.val_mul, hA, hMinv]; simp [Minv_mat, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hv00 : Valued.v (U.val 0 0 - 1) < 1 := hU00 ▸ hmul_lt hdet_inv.le
      (hmul_lt (Valued.v.map_sub_le (Valued.v.map_sub_le (hM_int 0 1) (hmul_le hb_le (hM_int 1 1))) hA01_le) hM_10)
    have hv11 : Valued.v (U.val 1 1 - 1) < 1 := hU11 ▸ hmul_lt hdet_inv.le
      (hmul_lt (hmul_le (Valued.v.map_sub_le (by rw [map_one]) (hmul_le (v_unif_lt_one v₁).le (v_unif_lt_one v₁).le)) (hM_int 0 1)) hM_10)
    have hv10 : Valued.v (U.val 1 0) < 1 := hU10 ▸ hmul_lt hdet_inv.le
      (by rw [show (ϖ.val * ϖ.val - 1) * M.val 1 0 * M.val 1 1 =
            M.val 1 1 * ((ϖ.val * ϖ.val - 1) * M.val 1 0) by ring]
          exact hmul_lt (hM_int 1 1) (hmul_lt (Valued.v.map_sub_le (hmul_le (v_unif_lt_one v₁).le (v_unif_lt_one v₁).le) (by rw [map_one])) hM_10))
    have hv01 : Valued.v (U.val 0 1) ≤ 1 := hU01 ▸ hmul_le hdet_inv.le
      (Valued.v.map_add_le (by rw [neg_mul, Valued.v.map_neg]; exact hmul_le (Valued.v.map_sub_le (hM_int 0 0) (hmul_le hb_le (hM_int 1 0))) (hM_int 0 1)) (hmul_le hA01_le (hM_int 0 0)))
    exact (proIwahori_iff_local U).mpr ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;>
      [exact (val_unit_of_sub_lt_one_loc hv00).le; exact hv01; exact hv10.le; exact (val_unit_of_sub_lt_one_loc hv11).le],
      hv10, hv00, hv11⟩
  · let x₀ : New.LocField v₁ := ϖ.val⁻¹ * M.val 1 0
    have hx₀ : Valued.v x₀ ≤ 1 := New.v_uniformizer_inv_mul_le_one_iff.mpr hM_10
    obtain ⟨r₀, hr₀⟩ := localResSec_sub_mul_lt_one
      ⟨x₀, New.mem_LocInt.mpr hx₀⟩ ⟨M.val 0 0, New.mem_LocInt.mpr (hM_int 0 0)⟩ hM_00
    let y₀ : New.LocField v₁ := ϖ.val⁻¹ * (x₀ - (localResSec v₁ r₀ : New.LocField v₁) * M.val 0 0)
    have hy₀ : Valued.v y₀ ≤ 1 := New.v_uniformizer_inv_mul_le_one_iff.mpr hr₀
    obtain ⟨r₁, hr₁⟩ := localResSec_sub_mul_lt_one
      ⟨y₀, New.mem_LocInt.mpr hy₀⟩ ⟨M.val 0 0, New.mem_LocInt.mpr (hM_int 0 0)⟩ hM_00
    refine ⟨(r₀, r₁), ?_⟩
    let b : New.LocField v₁ :=
      (localResSec v₁ r₀ : New.LocField v₁) + ϖ.val * (localResSec v₁ r₁ : New.LocField v₁)
    let A10 : New.LocField v₁ := ϖ.val⁻¹ * (x₀ - b * M.val 0 0)
    have hb_le : Valued.v b ≤ 1 := Valued.v.map_add_le (localResSec v₁ r₀).prop
      (hmul_le (v_unif_lt_one v₁).le (localResSec v₁ r₁).prop)
    have hA10_lt : Valued.v A10 < 1 := by
      rw [show A10 = ϖ.val * (ϖ.val⁻¹ * (y₀ - (localResSec v₁ r₁ : New.LocField v₁) * M.val 0 0)) by
        dsimp [A10, y₀, b]; field_simp [ϖ.ne_zero]; ring, map_mul]
      exact mul_lt_one_of_lt_of_le (v_unif_lt_one v₁) (New.v_uniformizer_inv_mul_le_one_iff.mpr hr₁)
    let U := (repUtMat v₁ true (r₀, r₁))⁻¹ * M * TauCeti.diagGL ![ϖ⁻¹, ϖ] * M⁻¹
    have hA : ((repUtMat v₁ true (r₀, r₁))⁻¹ * M * TauCeti.diagGL ![ϖ⁻¹, ϖ]).val =
        !![M.val 0 0, ϖ.val * ϖ.val * M.val 0 1; A10, M.val 1 1 - ϖ.val * b * M.val 0 1] := by
      refine Matrix.ext fun i j ↦ ?_
      rw [repUtMat]; simp only [↓reduceIte, _root_.mul_inv_rev, diagGL2_inv,
        Units.val_mul, localLowerUniGL]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, b, A10, x₀] <;> field_simp [ϖ.ne_zero] <;> ring
    have hU00 : U.val 0 0 - 1 = M.val.det⁻¹ * ((1 - ϖ.val * ϖ.val) * M.val 0 1 * M.val 1 0) := by
      rw [Units.val_mul, hA, hMinv]; simp [Minv_mat, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hdet_ne]; rw [Matrix.det_fin_two]; ring
    have hU11 : U.val 1 1 - 1 =
        M.val.det⁻¹ * ((-A10 * M.val 0 1 - ϖ.val * b * M.val 0 1 * M.val 0 0) + M.val 0 1 * M.val 1 0) := by
      rw [Units.val_mul, hA, hMinv]; simp [Minv_mat, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hdet_ne]; rw [Matrix.det_fin_two]; ring
    have hU10 : U.val 1 0 = M.val.det⁻¹ * (A10 * M.val 1 1 - (M.val 1 1 - ϖ.val * b * M.val 0 1) * M.val 1 0) := by
      rw [Units.val_mul, hA, hMinv]; simp [Minv_mat, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hU01 : U.val 0 1 = M.val.det⁻¹ * ((ϖ.val * ϖ.val - 1) * M.val 0 0 * M.val 0 1) := by
      rw [Units.val_mul, hA, hMinv]; simp [Minv_mat, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hv00 : Valued.v (U.val 0 0 - 1) < 1 := hU00 ▸ hmul_lt hdet_inv.le
      (hmul_lt (hmul_le (Valued.v.map_sub_le (by rw [map_one]) (hmul_le (v_unif_lt_one v₁).le (v_unif_lt_one v₁).le)) (hM_int 0 1)) hM_10)
    have hv11 : Valued.v (U.val 1 1 - 1) < 1 := hU11 ▸ hmul_lt hdet_inv.le
      (Valued.v.map_add_lt (Valued.v.map_sub_lt
        (by rw [neg_mul, Valued.v.map_neg, mul_comm]; exact hmul_lt (hM_int 0 1) hA10_lt)
        (by rw [show ϖ.val * b * M.val 0 1 * M.val 0 0 = (b * M.val 0 1 * M.val 0 0) * ϖ.val by ring]
            exact hmul_lt (hmul_le (hmul_le hb_le (hM_int 0 1)) (hM_int 0 0)) (v_unif_lt_one v₁)))
        (hmul_lt (hM_int 0 1) hM_10))
    have hv10 : Valued.v (U.val 1 0) < 1 := hU10 ▸ hmul_lt hdet_inv.le
      (Valued.v.map_sub_lt (by rw [mul_comm]; exact hmul_lt (hM_int 1 1) hA10_lt)
        (hmul_lt (Valued.v.map_sub_le (hM_int 1 1) (hmul_le (hmul_le (v_unif_lt_one v₁).le hb_le) (hM_int 0 1))) hM_10))
    have hv01 : Valued.v (U.val 0 1) ≤ 1 := hU01 ▸ hmul_le hdet_inv.le
      (hmul_le (hmul_le (Valued.v.map_sub_le (hmul_le (v_unif_lt_one v₁).le (v_unif_lt_one v₁).le) (by rw [map_one])) (hM_int 0 0)) (hM_int 0 1))
    exact (proIwahori_iff_local U).mpr ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;>
      [exact (val_unit_of_sub_lt_one_loc hv00).le; exact hv01; exact hv10.le; exact (val_unit_of_sub_lt_one_loc hv11).le],
      hv10, hv00, hv11⟩

end UtDefsAndCover
end Lib.HilbertGalois.Carayol
