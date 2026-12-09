module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeDefs
public import Lib.LocalGL.Iwahori.ParahoricStructure
import Lib.TateThesis.LocalFieldAtPlace
import Mathlib.RingTheory.PiTensorProduct

/-!
# Native `G'` Local `GL₂(E_{w₁})` Matrix Projection and Pro-`p` Iwahori Level

Defines `carayolLocalAlgHomAt`, `carayolSimilLocalMatrixAt`, `continuous_carayolSimilLocalMatrixAt`,
`carayolSimilProIwahoriAt`, and local evaluation identities on split-place Hecke elements.
-/

@[expose] public section

noncomputable section

open NumberField Matrix Submodule Valued
open scoped Quaternion NumberField Matrix

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section LocalMatrixAndProIwahori

private lemma evalAt_singleAtE_ne' {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    {v w : New.FinPlace (cmCompositum F d)} (h : v ≠ w)
    (x : (carayolLocalAlg D (cmCompositum F d) w)ˣ) :
    carayolEvalAtE D (cmCompositum F d) v (carayolSingleAtE D d w x).val = 1 :=
  QuaternionAlgebra.ext
    (by change (1 + New.singleAdele w (x.val.re - 1)) v = 1; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele w x.val.imI) v = 0; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele w x.val.imJ) v = 0; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele w x.val.imK) v = 0; simp [New.singleAdele_of_ne h])

private lemma evalAt_singleAtE_self' {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    (w : New.FinPlace (cmCompositum F d)) (x : (carayolLocalAlg D (cmCompositum F d) w)ˣ) :
    carayolEvalAtE D (cmCompositum F d) w (carayolSingleAtE D d w x).val = x.val :=
  QuaternionAlgebra.ext
    (by change (1 + New.singleAdele w (x.val.re - 1)) w = x.val.re; simp)
    (by change (New.singleAdele w x.val.imI) w = x.val.imI; simp)
    (by change (New.singleAdele w x.val.imJ) w = x.val.imJ; simp)
    (by change (New.singleAdele w x.val.imK) w = x.val.imK; simp)

/-- Local `B_{w₁} →+* M₂(E_{w₁})` induced by `φ₁ : D_{v₁} ≃ₐ M₂(F_{v₁})`. -/
def carayolLocalAlgHomAt {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F))) :
    carayolLocalAlg D (cmCompositum F d) w₁ →+* Matrix (Fin 2) (Fin 2) (New.LocField w₁) :=
  let incl := carayolLocFieldIncl d w₁
  let e1 : D.atFinPlace (w₁.below F) := ⟨1, 0, 0, 0⟩
  let eI : D.atFinPlace (w₁.below F) := ⟨0, 1, 0, 0⟩
  let eJ : D.atFinPlace (w₁.below F) := ⟨0, 0, 1, 0⟩
  let eK : D.atFinPlace (w₁.below F) := ⟨0, 0, 0, 1⟩
  let g (z : D.atFinPlace (w₁.below F)) : Matrix (Fin 2) (Fin 2) (New.LocField w₁) :=
    (φ₁ z).map incl
  let ca : New.LocField w₁ := incl (algebraMap F (New.LocField (w₁.below F)) D.a)
  let cb : New.LocField w₁ := incl (algebraMap F (New.LocField (w₁.below F)) D.b)
  have hg1 : g e1 = 1 := by
    change (φ₁ 1).map incl = 1
    rw [map_one]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hg_mul (x y : D.atFinPlace (w₁.below F)) : g (x * y) = g x * g y := by
    dsimp only [g]; rw [map_mul]; exact RingHom.mapMatrix_apply incl (φ₁ x * φ₁ y) ▸ map_mul _ _ _
  have hg_smul (c : New.LocField (w₁.below F)) (x : D.atFinPlace (w₁.below F)) :
      g (c • x) = incl c • g x := by
    dsimp only [g]; rw [_root_.map_smul]; ext i j; simp [smul_eq_mul]
  have hII : g eI * g eI = ca • 1 := by
    rw [← hg_mul, show eI * eI = algebraMap F (New.LocField (w₁.below F)) D.a • e1 by
      ext <;> simp [eI, e1, Algebra.smul_def], hg_smul, hg1]
  have hJJ : g eJ * g eJ = cb • 1 := by
    rw [← hg_mul, show eJ * eJ = algebraMap F (New.LocField (w₁.below F)) D.b • e1 by
      ext <;> simp [eJ, e1, Algebra.smul_def], hg_smul, hg1]
  have hIJ : g eI * g eJ = g eK := by rw [← hg_mul]; congr 1; ext <;> simp [eI, eJ, eK]
  have hJI : g eJ * g eI = -g eK := by
    rw [← hg_mul, show eJ * eI = (-1 : New.LocField (w₁.below F)) • eK by
      ext <;> simp [eI, eJ, eK, Algebra.smul_def], hg_smul, map_neg, map_one, neg_one_smul]
  have hIK : g eI * g eK = ca • g eJ := by
    rw [← hg_mul, show eI * eK = algebraMap F (New.LocField (w₁.below F)) D.a • eJ by
      ext <;> simp [eI, eJ, eK, Algebra.smul_def], hg_smul]
  have hKI : g eK * g eI = -ca • g eJ := by
    rw [← hg_mul, show eK * eI = (-algebraMap F (New.LocField (w₁.below F)) D.a) • eJ by
      ext <;> simp [eI, eJ, eK, Algebra.smul_def], hg_smul, map_neg, neg_smul]
  have hKJ : g eK * g eJ = cb • g eI := by
    rw [← hg_mul, show eK * eJ = algebraMap F (New.LocField (w₁.below F)) D.b • eI by
      ext <;> simp [eI, eJ, eK, Algebra.smul_def], hg_smul]
  have hJK : g eJ * g eK = -cb • g eI := by
    rw [← hg_mul, show eJ * eK = (-algebraMap F (New.LocField (w₁.below F)) D.b) • eI by
      ext <;> simp [eI, eJ, eK, Algebra.smul_def], hg_smul, map_neg, neg_smul]
  have hKK : g eK * g eK = -(ca * cb) • 1 := by
    rw [← hg_mul, show eK * eK = (-(algebraMap F (New.LocField (w₁.below F)) D.a *
        algebraMap F (New.LocField (w₁.below F)) D.b)) • e1 by
      ext <;> simp [eK, e1, Algebra.smul_def], hg_smul, hg1, map_neg, map_mul]
  { toFun x := x.re • 1 + x.imI • g eI + x.imJ • g eJ + x.imK • g eK
    map_one' := by simp
    map_zero' := by simp
    map_add' x y := by simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
      QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, add_smul]; abel
    map_mul' x y := by
      have ha_eq : ((New.evalAt w₁).comp ((algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d))).comp
          (algebraMap F (cmCompositum F d)))) D.a = ca := (carayolLocFieldIncl_algebraMap d w₁ D.a).symm
      have hb_eq : ((New.evalAt w₁).comp ((algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d))).comp
          (algebraMap F (cmCompositum F d)))) D.b = cb := (carayolLocFieldIncl_algebraMap d w₁ D.b).symm
      simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
        QuaternionAlgebra.imK_mul, ha_eq, hb_eq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        one_mul, mul_one, hII, hJJ, hIJ, hJI, hIK, hKI, hKJ, hJK, hKK, smul_smul, zero_mul, add_zero]
      simp only [add_smul, sub_smul, smul_add, smul_neg]
      module }

lemma carayolLocalAlgHomAt_smul {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (c : New.LocField w₁) :
    carayolLocalAlgHomAt w₁ φ₁ ⟨c, 0, 0, 0⟩ = c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w₁)) := by
  simp [carayolLocalAlgHomAt]

lemma carayolLocalAlgHomAt_localQuatIncl {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (x : D.atFinPlace (w₁.below F)) :
    carayolLocalAlgHomAt w₁ φ₁ (carayolLocalQuatIncl D d w₁ x) =
      (φ₁ x).map (carayolLocFieldIncl d w₁) := by
  let e1 : D.atFinPlace (w₁.below F) := ⟨1, 0, 0, 0⟩
  let eI : D.atFinPlace (w₁.below F) := ⟨0, 1, 0, 0⟩
  let eJ : D.atFinPlace (w₁.below F) := ⟨0, 0, 1, 0⟩
  let eK : D.atFinPlace (w₁.below F) := ⟨0, 0, 0, 1⟩
  have hx : x = x.re • e1 + x.imI • eI + x.imJ • eJ + x.imK • eK :=
    QuaternionAlgebra.ext (by simp [e1, eI, eJ, eK]) (by simp [e1, eI, eJ, eK])
      (by simp [e1, eI, eJ, eK]) (by simp [e1, eI, eJ, eK])
  have hmap (c : New.LocField (w₁.below F)) (y : D.atFinPlace (w₁.below F)) :
      ((φ₁ (c • y)).map (carayolLocFieldIncl d w₁)) =
        carayolLocFieldIncl d w₁ c • ((φ₁ y).map (carayolLocFieldIncl d w₁)) := by
    ext i j; simp [_root_.map_smul, smul_eq_mul]
  have h1 : (φ₁ e1).map (carayolLocFieldIncl d w₁) = 1 := by
    have : e1 = 1 := rfl; rw [this, map_one]; ext i j; fin_cases i <;> fin_cases j <;> simp
  conv_rhs => rw [hx, map_add, map_add, map_add, Matrix.map_add _ (map_add _),
    Matrix.map_add _ (map_add _), Matrix.map_add _ (map_add _),
    hmap, hmap, hmap, hmap, h1]
  rfl

/-- Local `GL₂(E_{w₁})` projection `carayolSimilAdelic D d →* GL₂(E_{w₁})`. -/
def carayolSimilLocalMatrixAt {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F))) :
    carayolSimilAdelic D d →* GL (Fin 2) (New.LocField w₁) :=
  ((Units.map (carayolLocalAlgHomAt w₁ φ₁).toMonoidHom).comp
    (Units.map (carayolEvalAtE D (cmCompositum F d) w₁).toMonoidHom)).comp
      (carayolSimilAdelic D d).subtype

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma continuous_quat_coordE {T : Type*} [TopologicalSpace T] {c₁ c₂ c₃ : T} (i : Fin 4) :
    Continuous (fun x : QuaternionAlgebra T c₁ c₂ c₃ ↦ QuaternionAlgebra.equivTuple c₁ c₂ c₃ x i) :=
  (continuous_apply i).comp continuous_induced_dom

lemma continuous_carayolSimilLocalMatrixAt {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F))) :
    Continuous (carayolSimilLocalMatrixAt w₁ φ₁) := by
  let E := cmCompositum F d
  let incl := carayolLocFieldIncl d w₁
  let MI := (φ₁ ⟨0, 1, 0, 0⟩).map incl
  let MJ := (φ₁ ⟨0, 0, 1, 0⟩).map incl
  let MK := (φ₁ ⟨0, 0, 0, 1⟩).map incl
  have hev : Continuous (carayolEvalAtE D E w₁ : carayolAdelicAlg D E → carayolLocalAlg D E w₁) :=
    continuous_induced_rng.mpr <| continuous_pi fun i ↦ by
      fin_cases i <;> [exact (New.continuous_evalAt w₁).comp (continuous_quat_coordE 0);
        exact (New.continuous_evalAt w₁).comp (continuous_quat_coordE 1);
        exact (New.continuous_evalAt w₁).comp (continuous_quat_coordE 2);
        exact (New.continuous_evalAt w₁).comp (continuous_quat_coordE 3)]
  have hφ : Continuous (carayolLocalAlgHomAt w₁ φ₁) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    change Continuous fun x : carayolLocalAlg D E w₁ ↦
      x.re * (1 : Matrix (Fin 2) (Fin 2) (New.LocField w₁)) i j +
        x.imI * MI i j + x.imJ * MJ i j + x.imK * MK i j
    exact ((((continuous_quat_coordE 0).mul continuous_const).add
      ((continuous_quat_coordE 1).mul continuous_const)).add
      ((continuous_quat_coordE 2).mul continuous_const)).add
      ((continuous_quat_coordE 3).mul continuous_const)
  exact Units.continuous_iff.mpr
    ⟨((hφ.comp hev).comp Units.continuous_val).comp continuous_subtypeVal,
     ((hφ.comp hev).comp Units.continuous_coe_inv).comp continuous_subtypeVal⟩

/-- Pro-`p` Iwahori subgroup of `G'(𝔸_f)` at `w₁`: `K₀ ∩ (proIwahori w₁)`. -/
def carayolSimilProIwahoriAt {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (K₀ : Subgroup (carayolSimilAdelic D d)) : Subgroup (carayolSimilAdelic D d) :=
  K₀ ⊓ (New.proIwahori (n := Fin 2) (F := New.LocField w₁)).comap (carayolSimilLocalMatrixAt w₁ φ₁)

lemma isOpen_carayolSimilProIwahoriAt {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    {K₀ : Subgroup (carayolSimilAdelic D d)} (hK₀ : IsOpen (K₀ : Set (carayolSimilAdelic D d))) :
    IsOpen (carayolSimilProIwahoriAt w₁ φ₁ K₀ : Set (carayolSimilAdelic D d)) :=
  hK₀.inter (New.isOpen_proIwahori.preimage (continuous_carayolSimilLocalMatrixAt w₁ φ₁))

def carayolGPrimeNeatLevel_of_le {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K₀ K' : Subgroup (carayolSimilAdelic D d)} (hK' : K' ≤ K₀)
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K₀) : CarayolGPrimeNeatLevel D 𝒪 d K' :=
  { hNeat with
    hK_scale := fun _ hk ↦ hNeat.hK_scale _ (hK' hk)
    hK_order := fun _ hk ↦ hNeat.hK_order _ (hK' hk)
    hK_fac := fun _ hk ↦ hNeat.hK_fac _ (hK' hk)
    hK_congr_p := fun _ hk ↦ hNeat.hK_congr_p _ (hK' hk) }

lemma carayolSimilLocalMatrixAt_splitHeckeElem {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d)) (hstar₁ : star w₁ ≠ w₁)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (a b : (New.LocField (w₁.below F))ˣ) :
    carayolSimilLocalMatrixAt w₁ φ₁ (carayolSplitHeckeElem w₁ hstar₁ φ₁ a b) =
      TauCeti.diagGL ![Units.map (carayolLocFieldIncl d w₁).toMonoidHom a,
        Units.map (carayolLocFieldIncl d w₁).toMonoidHom b] := by
  apply Units.ext
  change carayolLocalAlgHomAt w₁ φ₁ (carayolEvalAtE D (cmCompositum F d) w₁
      (carayolSplitHeckeRaw w₁ φ₁ a b).val) = _
  rw [carayolSplitHeckeRaw, Units.val_mul, map_mul, evalAt_singleAtE_self',
    evalAt_singleAtE_ne' d hstar₁.symm, mul_one]
  change carayolLocalAlgHomAt w₁ φ₁ (carayolLocalQuatIncl D d w₁
      (Units.map φ₁.symm.toMonoidHom (TauCeti.diagGL ![a, b])).val) = _
  rw [carayolLocalAlgHomAt_localQuatIncl]
  change ((φ₁ (φ₁.symm (TauCeti.diagGL ![a, b]).val)).map (carayolLocFieldIncl d w₁)) = _
  rw [φ₁.apply_symm_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma carayolSimilLocalMatrixAt_splitUnit_ne {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    {w₂ : New.FinPlace (cmCompositum F d)} (hstar₂ : star w₂ ≠ w₂)
    (hne : w₂.below F ≠ w₁.below F) (y : (D.atFinPlace (w₂.below F))ˣ) :
    carayolSimilLocalMatrixAt w₁ φ₁ (carayolSplitUnitElem w₂ hstar₂ y) = 1 := by
  have h1 : w₁ ≠ w₂ := fun h ↦ hne (congrArg (·.below F) h).symm
  have h2 : w₁ ≠ star w₂ := fun h ↦ hne ((star_place_below_eq w₂).symm.trans (congrArg (·.below F) h).symm)
  apply Units.ext
  change carayolLocalAlgHomAt w₁ φ₁ (carayolEvalAtE D (cmCompositum F d) w₁
      (carayolSplitUnitRaw w₂ y).val) = 1
  rw [carayolSplitUnitRaw, Units.val_mul, map_mul, evalAt_singleAtE_ne' d h1,
    evalAt_singleAtE_ne' d h2, mul_one, map_one]

end LocalMatrixAndProIwahori

end Lib.HilbertGalois.Carayol
