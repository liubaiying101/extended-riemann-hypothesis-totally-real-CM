module

public import Lib.HilbertGalois.Carayol.CarayolBergmanWoodsHoleEllipticDual
public import Lib.HilbertGalois.Carayol.CarayolGPrimeHeckeOp
public import Lib.HilbertGalois.Carayol.CarayolGPrimeUtMat
import Lib.HilbertGalois.Carayol.CarayolGPrimeUtSum

/-!
# Native `G'` `U_t`/`U_t⁻` Intertwining with `Dˣ(𝔸_f)`

Proves:
* `indefQuatHecke_ut_eq_sum`: explicit `(ResField v₁ × ResField v₁)` coset sum on `Dˣ(𝔸_f)`.
* `carayolSimilExtend_gPrimeUt_eq`: intertwining `gPrimeHeckeOp` at `carayolSimilUtElem` on
  `carayolSimilExtend f χ` with `indefQuatHeckeUt` / `indefQuatHeckeUtInv`.
* `carayolSimilExtend_ne_zero_of_one`: nonvanishing of `carayolSimilExtend` from `f_D z₀ 1 ≠ 0`.
-/

@[expose] public section

noncomputable section

open Complex NumberField DoubleCoset Matrix Valued UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section UtIntertwine

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma carayolQuatScalarUnit_comm {D : QuatAlg F} (c : (New.𝔸f F)ˣ) (x : D.QuatAdelic) :
    x * carayolQuatScalarUnit D c = carayolQuatScalarUnit D c * x :=
  Units.ext <| by
    rcases x.val with ⟨a, b, d₁, e₁⟩
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      simp [carayolQuatScalarUnit, mul_comm]

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma indefQuatHecke_ut_eq_sum {D : QuatAlg F} (v₁ : New.FinPlace F)
    (φ₁ : D.atFinPlace v₁ ≃ₐ[New.LocField v₁] Matrix (Fin 2) (Fin 2) (New.LocField v₁))
    {K_D : Subgroup D.QuatAdelic} (hmax : IsMaximalCompactAt D K_D v₁ φ₁) (isDual : Bool)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (f : UpperHalfPlane → D.QuatAdelic → V)
    (hfK : ∀ u ∈ carayolProIwahoriAt D v₁ φ₁ K_D, ∀ z g, f z (g * u) = f z g)
    [Fintype (New.ResField v₁)] :
    let ϖ := New.uniformizer v₁
    let K'_D := carayolProIwahoriAt D v₁ φ₁ K_D
    let g_D := if isDual then D.diagAtPlace v₁ φ₁ ϖ⁻¹ ϖ else D.diagAtPlace v₁ φ₁ ϖ ϖ⁻¹
    ∀ z g, indefQuatHeckeOp g_D K'_D f z g = ∑ p : New.ResField v₁ × New.ResField v₁,
      f z (g * D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (repUtMat v₁ isDual p))) := by
  intro ϖ K'_D g_D z g
  let reps (p : New.ResField v₁ × New.ResField v₁) :=
    D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom (repUtMat v₁ isDual p))
  have hK'_pro {M : GL (Fin 2) (New.LocField v₁)} (hM : M ∈ New.proIwahori) :
      D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom M) ∈ K'_D := by
    obtain ⟨M₀, hM₀⟩ := New.mem_intGL.mpr ⟨fun i j ↦ New.mem_LocInt.mpr ((New.mem_proIwahori.mp hM).1 i j),
      fun i j ↦ New.mem_LocInt.mpr ((New.mem_proIwahori.mp (New.proIwahori.inv_mem hM)).1 i j)⟩
    refine ⟨(congrArg (fun X ↦ D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom X) ∈ K_D) hM₀).mp
        (hmax.1 M₀), ?_⟩
    change Units.map φ₁.toMonoidHom (D.evalAt v₁ (D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom M))) ∈
      New.proIwahori
    rw [evalAt_singleQuat_self]
    exact (Units.ext (by simp) : Units.map φ₁.toMonoidHom (Units.map φ₁.symm.toMonoidHom M) = M).symm ▸ hM
  have hmem (p : New.ResField v₁ × New.ResField v₁) : reps p ∈ DoubleCoset.doubleCoset g_D (K'_D : Set _) K'_D := by
    let b : New.LocField v₁ := (localResSec v₁ p.1 : New.LocField v₁) + ϖ.val * (localResSec v₁ p.2 : New.LocField v₁)
    let M_uni := if isDual then localLowerUniGL (ϖ.val * b) else localUpperUniGL b
    have hb_le : Valued.v b ≤ 1 := Valued.v.map_add_le (localResSec v₁ p.1).prop
      (by rw [map_mul]; exact mul_le_one' (v_unif_lt_one v₁).le (localResSec v₁ p.2).prop)
    have hwb_lt : Valued.v (ϖ.val * b) < 1 := by
      rw [map_mul]; exact mul_lt_one_of_lt_of_le (v_unif_lt_one v₁) hb_le
    have hM_pro : M_uni ∈ New.proIwahori := by
      cases isDual
      · exact (proIwahori_iff_local _).mpr ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;>
          simp [M_uni, localUpperUniGL, hb_le], by simp [M_uni, localUpperUniGL],
          by simp [M_uni, localUpperUniGL], by simp [M_uni, localUpperUniGL]⟩
      · exact (proIwahori_iff_local _).mpr ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;>
          [simp [M_uni, localLowerUniGL]; simp [M_uni, localLowerUniGL];
           (simp only [M_uni, localLowerUniGL]; exact hwb_lt.le); simp [M_uni, localLowerUniGL]],
          by simpa [M_uni, localLowerUniGL] using hwb_lt,
          by simp [M_uni, localLowerUniGL], by simp [M_uni, localLowerUniGL]⟩
    refine DoubleCoset.mem_doubleCoset.mpr ⟨_, hK'_pro hM_pro, 1, K'_D.one_mem, ?_⟩
    rw [mul_one]
    cases isDual <;>
      · dsimp only [reps, g_D, QuatAlg.diagAtPlace]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← (D.singleQuatUnit v₁).map_mul, ← map_mul]
        congr 2
  have hinj : Function.Injective fun p ↦ (reps p : D.QuatAdelic ⧸ K'_D) := fun p₁ p₂ hq ↦ by
    have hpro : carayolLocalMatrixAt D v₁ φ₁ ((reps p₁)⁻¹ * reps p₂) ∈ New.proIwahori :=
      (QuotientGroup.eq.mp hq).2
    have hloc (p) : carayolLocalMatrixAt D v₁ φ₁ (reps p) = repUtMat v₁ isDual p := Units.ext <| by
      change φ₁ (D.evalAt v₁ _).val = _; rw [evalAt_singleQuat_self]; exact φ₁.apply_symm_apply _
    rw [map_mul, map_inv, hloc, hloc] at hpro
    have hm := (proIwahori_iff_local _).mp hpro
    refine localResSec_pair_inj isDual ?_
    have hdiag (a b : (New.LocField v₁)ˣ) : (TauCeti.diagGL ![a, b])⁻¹ = TauCeti.diagGL ![a⁻¹, b⁻¹] :=
      inv_eq_of_mul_eq_one_right <| Units.ext <| Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    cases isDual
    · have hmat01 : ((repUtMat v₁ false p₁)⁻¹ * repUtMat v₁ false p₂).val 0 1 =
          ϖ.val⁻¹ * ϖ.val⁻¹ * (((localResSec v₁ p₂.1 : New.LocField v₁) + ϖ.val * localResSec v₁ p₂.2) -
            ((localResSec v₁ p₁.1 : New.LocField v₁) + ϖ.val * localResSec v₁ p₁.2)) := by
        rw [repUtMat, repUtMat]; simp only [Bool.false_eq_true, ↓reduceIte, _root_.mul_inv_rev,
          hdiag, Units.val_mul, localUpperUniGL]
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal]; ring
      have h01 := hm.1 0 1
      rw [hmat01] at h01; exact h01
    · have hmat10 : ((repUtMat v₁ true p₁)⁻¹ * repUtMat v₁ true p₂).val 1 0 =
          ϖ.val⁻¹ * (((localResSec v₁ p₂.1 : New.LocField v₁) + ϖ.val * localResSec v₁ p₂.2) -
            ((localResSec v₁ p₁.1 : New.LocField v₁) + ϖ.val * localResSec v₁ p₁.2)) := by
        rw [repUtMat, repUtMat]; simp only [↓reduceIte, _root_.mul_inv_rev, hdiag,
          Units.val_mul, localLowerUniGL]
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal]; field_simp [ϖ.ne_zero]; ring
      have h10 := hm.2.1
      rw [hmat10] at h10; exact h10
  have hcover : ∀ k ∈ K'_D, ∃ p, (reps p : D.QuatAdelic ⧸ K'_D) = ((k * g_D : D.QuatAdelic) : _) := fun k hk ↦ by
    let M := carayolLocalMatrixAt D v₁ φ₁ k
    have hm := (proIwahori_iff_local M).mp hk.2
    obtain ⟨p, hp_pro⟩ := utMat_cover isDual hm.1 hm.2.1
      (val_unit_of_sub_lt_one_loc hm.2.2.1) (val_unit_of_sub_lt_one_loc hm.2.2.2)
    let M_ut := if isDual then TauCeti.diagGL ![ϖ⁻¹, ϖ] else TauCeti.diagGL ![ϖ, ϖ⁻¹]
    have hdiff : (reps p)⁻¹ * (k * g_D) * k⁻¹ =
        D.singleQuatUnit v₁ (Units.map φ₁.symm.toMonoidHom ((repUtMat v₁ isDual p)⁻¹ * M * M_ut * M⁻¹)) :=
      quatAdelic_ext_ut fun u ↦ by
        rcases eq_or_ne u v₁ with rfl | hu
        · simp only [map_mul, map_inv, reps, g_D, evalAt_singleQuat_self, M, carayolLocalMatrixAt]
          apply Units.ext; apply φ₁.injective
          simp [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, φ₁.apply_symm_apply, mul_assoc]
          cases isDual <;> simp [M_ut, QuatAlg.diagAtPlace, evalAt_singleQuat_self, φ₁.apply_symm_apply]
        · simp only [map_mul, map_inv, reps, g_D, evalAt_singleQuat_ne hu, one_mul, inv_one]
          cases isDual <;> simp [QuatAlg.diagAtPlace, evalAt_singleQuat_ne hu]
    refine ⟨p, QuotientGroup.eq.mpr ?_⟩
    rw [show (reps p)⁻¹ * (k * g_D) = ((reps p)⁻¹ * (k * g_D) * k⁻¹) * k by group, hdiff]
    exact K'_D.mul_mem (hK'_pro hp_pro) hk
  obtain ⟨ψ, hψ⟩ := doubleCoset_bijection_of_cover K'_D g_D reps hmem hinj hcover
  have : Finite (DecompQuotient K'_D K'_D g_D) := Finite.of_equiv _ ψ.symm
  let : Fintype (DecompQuotient K'_D K'_D g_D) := Fintype.ofFinite _
  change (quatHeckeOp g_D K'_D (f z)) g = _
  rw [quatHeckeOp, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_apply]
  refine Fintype.sum_bijective ψ ψ.bijective _ _ fun w ↦ ?_
  have hu : (reps (ψ w))⁻¹ * ((w.out : D.QuatAdelic) * g_D) ∈ K'_D := QuotientGroup.eq.mp (hψ w)
  change f z (g * ((w.out : D.QuatAdelic) * g_D)) = f z (g * reps (ψ w))
  rw [show (w.out : D.QuatAdelic) * g_D = reps (ψ w) * ((reps (ψ w))⁻¹ * ((w.out : _) * g_D)) by group,
    ← mul_assoc, hfK _ hu]

theorem carayolSimilExtend_gPrimeUt_eq {D : QuatAlg F} (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d)) (hstar₁ : star w₁ ≠ w₁)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    {K₀ : Subgroup (carayolSimilAdelic D d)} (hKo : IsOpen (K₀ : Set (carayolSimilAdelic D d)))
    (hNeat₀ : CarayolGPrimeNeatLevel D 𝒪 d K₀)
    (hK₀_v₁ : ∀ M ∈ New.proIwahori (n := Fin 2) (F := New.LocField (w₁.below F)),
      M.val.det = 1 → ∀ hdet,
      carayolD1ToSimil d ⟨D.singleQuatUnit (w₁.below F) (Units.map φ₁.symm.toMonoidHom M), hdet⟩ ∈ K₀)
    {K_D : Subgroup D.QuatAdelic} (hmax : IsMaximalCompactAt D K_D (w₁.below F) φ₁)
    {V : Type*} [AddCommGroup V] [Module ℂ V] {f : UpperHalfPlane → D.QuatAdelic → V}
    (hf_K' : ∀ u ∈ carayolProIwahoriAt D (w₁.below F) φ₁ K_D, ∀ z g, f z (g * u) = f z g)
    {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    (hω : ∀ (c : (New.𝔸f F)ˣ) (z : UpperHalfPlane) (g : D.QuatAdelic),
      f z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • f z g)
    {χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ}
    (hχ : ∀ a : (New.𝔸f F)ˣ, χ (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) = ω_D a)
    (hfG'_K' : ∀ u ∈ carayolSimilProIwahoriAt w₁ φ₁ K₀, ∀ z g,
      carayolSimilExtend f χ z (g * u) = carayolSimilExtend f χ z g)
    (isDual : Bool) (z : UpperHalfPlane) (g : carayolSimilAdelic D d) :
    gPrimeHeckeOp (carayolSimilUtElem w₁ φ₁ isDual) (carayolSimilProIwahoriAt w₁ φ₁ K₀)
      (carayolSimilExtend f χ z) g =
    carayolSimilExtend ((if isDual then indefQuatHeckeUtInv D (w₁.below F) φ₁ (carayolProIwahoriAt D (w₁.below F) φ₁ K_D)
      else indefQuatHeckeUt D (w₁.below F) φ₁ (carayolProIwahoriAt D (w₁.below F) φ₁ K_D)) f) χ z g := by
  let : Fintype (New.ResField (w₁.below F)) := Fintype.ofFinite _
  have hsum := (gPrimeUt_eq_sum 𝒪 w₁ hstar₁ φ₁ hKo hNeat₀ hK₀_v₁ isDual).2
    (carayolSimilExtend f χ) hfG'_K' z g
  rw [hsum]
  obtain ⟨e_g, q_g, hg⟩ := carayolSimilAdelic_factor_quat_cm g
  have hterm (p : New.ResField (w₁.below F) × New.ResField (w₁.below F)) :
      carayolSimilExtend f χ z (g * carayolSimilUtRep w₁ φ₁ isDual p) =
        (χ e_g : ℂ) • f z (q_g * D.singleQuatUnit (w₁.below F) (Units.map φ₁.symm.toMonoidHom (repUtMat _ isDual p))) := by
    have hrep_fac : (carayolSimilUtRep w₁ φ₁ isDual p).val =
        Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom 1 *
          carayolQuatInclAdelic D (cmCompositum F d)
            (D.singleQuatUnit (w₁.below F) (Units.map φ₁.symm.toMonoidHom (repUtMat _ isDual p))) := by
      rw [map_one, one_mul]; rfl
    rw [carayolSimilExtend_mul_cm_quat hω hχ z g _ hg hrep_fac, map_one, Units.val_one, one_smul]
  simp_rw [hterm, ← Finset.smul_sum]
  have h_ut_sum := indefQuatHecke_ut_eq_sum (w₁.below F) φ₁ hmax isDual f hf_K' z q_g
  have hω_ut (c : (New.𝔸f F)ˣ) (z' : UpperHalfPlane) (g' : D.QuatAdelic) :
      (if isDual then indefQuatHeckeUtInv D (w₁.below F) φ₁ (carayolProIwahoriAt D (w₁.below F) φ₁ K_D)
        else indefQuatHeckeUt D (w₁.below F) φ₁ (carayolProIwahoriAt D (w₁.below F) φ₁ K_D)) f z'
        (g' * carayolQuatScalarUnit D c) =
      (ω_D c : ℂ) • (if isDual then indefQuatHeckeUtInv D (w₁.below F) φ₁ (carayolProIwahoriAt D (w₁.below F) φ₁ K_D)
        else indefQuatHeckeUt D (w₁.below F) φ₁ (carayolProIwahoriAt D (w₁.below F) φ₁ K_D)) f z' g' := by
    have h_ut_eq := indefQuatHecke_ut_eq_sum (w₁.below F) φ₁ hmax isDual f hf_K'
    have h_lhs : (if isDual then indefQuatHeckeUtInv D (w₁.below F) φ₁ (carayolProIwahoriAt D (w₁.below F) φ₁ K_D)
        else indefQuatHeckeUt D (w₁.below F) φ₁ (carayolProIwahoriAt D (w₁.below F) φ₁ K_D)) f z'
          (g' * carayolQuatScalarUnit D c) = ∑ p : New.ResField (w₁.below F) × New.ResField (w₁.below F),
        f z' (g' * carayolQuatScalarUnit D c *
          D.singleQuatUnit (w₁.below F) (Units.map φ₁.symm.toMonoidHom (repUtMat (w₁.below F) isDual p))) := by
      cases isDual <;> exact h_ut_eq z' _
    have h_rhs : (if isDual then indefQuatHeckeUtInv D (w₁.below F) φ₁ (carayolProIwahoriAt D (w₁.below F) φ₁ K_D)
        else indefQuatHeckeUt D (w₁.below F) φ₁ (carayolProIwahoriAt D (w₁.below F) φ₁ K_D)) f z' g' =
        ∑ p : New.ResField (w₁.below F) × New.ResField (w₁.below F),
          f z' (g' * D.singleQuatUnit (w₁.below F) (Units.map φ₁.symm.toMonoidHom (repUtMat (w₁.below F) isDual p))) := by
      cases isDual <;> exact h_ut_eq z' g'
    rw [h_lhs, h_rhs]
    refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans (Finset.smul_sum).symm
    rw [mul_assoc g', ← carayolQuatScalarUnit_comm c, ← mul_assoc g', hω c z' _]
  rw [carayolSimilExtend_apply hω_ut hχ z g hg]
  congr 1; cases isDual <;> exact h_ut_sum.symm

lemma carayolSimilExtend_ne_zero_of_one {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f_D : UpperHalfPlane → D.QuatAdelic → V} {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    (hω : ∀ (c : (New.𝔸f F)ˣ) (z : UpperHalfPlane) (g : D.QuatAdelic),
      f_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • f_D z g)
    {χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ}
    (hχ : ∀ a : (New.𝔸f F)ˣ, χ (Units.map (New.finAdeleIncl F (cmCompositum F d)).toMonoidHom a) = ω_D a)
    {z₀ : UpperHalfPlane} (h1 : f_D z₀ 1 ≠ 0) :
    carayolSimilExtend f_D χ ≠ 0 := fun h0 ↦ h1 <| by
  have h_one : (1 : carayolSimilAdelic D d).val =
      Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom 1 *
        carayolQuatInclAdelic D (cmCompositum F d) 1 := by simp
  have hv := congrFun (congrFun h0 z₀) 1
  rw [carayolSimilExtend_apply hω hχ z₀ 1 h_one, map_one, Units.val_one, one_smul] at hv
  exact hv

end UtIntertwine

end Lib.HilbertGalois.Carayol
