module

public import Lib.AlgebraicGeometry.Degeneration.ThetaValuation
public import Lib.AlgebraicGeometry.Degeneration.UniformizationPoints
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Pullback
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.RigidTwoUnit
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.TorsionUniformization
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matching the Algebraic 2-Torsion Invariant `rmE0PointFn` with Rigid-Analytic `E₀`

Combines `rigidTwoFrame_eval_witness` (`RigidTwoUnit`), `exists_twoTorsion_lift`
(`TorsionUniformization`), and the characteristic-polynomial helpers in `RigidTwoBase` to construct
the `2^(2g)` 2-torsion witnesses `(x2, y2)` on `G_m^g / Y` and prove
`(eval 1 (w.F_laurent k)) ^ (4 * 2^g) * rmE0PointFn X k (.of F₁) (arcBaseMapF₁ arc E' F₁) = E₀`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry Lib.AlgebraicGeometry.Degeneration
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField CategoryTheory.Obj CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

section RigidTwoMatch

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  [Fintype (RMLevelIndex P e (r * r * n))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
  {X : RMConcreteFamily P he hn hr hr1 i ιO C} {w₀ : C.scheme.left}
  (arc : RMGenericArc X w₀)
  {V' E' : Type} [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
  [Field E'] [Algebra V' E'] [IsFractionRing V' E'] [Algebra arc.E E']
  {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜]
  (eA : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅
    (arc.abelianVariety.baseChange E').toOver) [IsMonHom eA.hom]
  {M_tor : ℕ} {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
  [CharZero F₁] [Algebra E' F₁] [Algebra arc.E F₁] [IsScalarTower arc.E E' F₁]
  [NormedAlgebra (DVRFrac V' E') F₁]
  [IsCommMonObj ((Over.pullback (Spec.algebraMap E' F₁)).obj
    ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜))]
  (w : UniformizationPointsWitness (g := Module.finrank ℚ F) V' E' 𝒜
    (X.N_U.pull (genericFibreToFamily arc eA)) M_tor F₁)

omit [Algebra arc.E F₁] [IsScalarTower arc.E E' F₁]
  [IsCommMonObj ((Over.pullback (Spec.algebraMap E' F₁)).obj
    ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜))] in
private lemma rmTwoTorsionTheta4Section_eval_witness
    (χ₀ : Fin (Module.finrank ℚ F) → ℤ)
    (hsym : ∀ y : w.u_F₁.ker, w.a.d y = w.a.d y⁻¹ * evalChar χ₀ y.1)
    (k : RMLevelIndex P e (r * r * n)) (hk : EntireLaurent.eval (L := F₁) 1 (w.F_laurent k) ≠ 0)
    (x : Fin (Module.finrank ℚ F) → F₁ˣ) (y_δ : w.u_F₁.ker) (hx2 : x ^ 2 = y_δ.1)
    (u : Spec (.of F₁) ⟶ (rmTwoTorsion X).carrier)
    (hu_p : u ≫ (rmTwoTorsion X).structureMap = arcBaseMapF₁ arc E' F₁)
    (hu_ι : u ≫ (rmTwoTorsionι X).left = (w.u_F₁ x).left ≫ famProj arc eA) :
    New.PointFn.ofSection (rmTwoTorsionTheta4Section X k) (.of F₁) u =
      w.a.rigidTwoVal χ₀ (w.F_laurent 0) x y_δ / (EntireLaurent.eval (L := F₁) 1 (w.F_laurent k)) ^ 4 := by
  let c_k := EntireLaurent.eval (L := F₁) 1 (w.F_laurent k)
  have htk : New.LandsIn (arcBaseMapF₁ arc E' F₁) (((levelCoordBundle C 0).pull X.U_ab.ι).opens k) :=
    landsIn_levelCoordBundle_of_eval_one_ne_zero arc eA w hk
  have hc_x : X.N_U.IsHomogeneousCoords ((w.u_F₁ x).left ≫ famProj arc eA)
      (fun j ↦ EntireLaurent.eval (L := F₁) x (w.F_laurent j)) := by
    have h1 := w.hF_coords x
    rw [IsHomogeneousCoords.pull_iff, IsHomogeneousCoords.pull_iff, Category.assoc] at h1
    exact h1
  obtain ⟨j, hj⟩ := X.N_U.exists_landsIn ((w.u_F₁ x).left ≫ famProj arc eA)
  have hj_ne : EntireLaurent.eval (L := F₁) x (w.F_laurent j) ≠ 0 :=
    isUnit_iff_ne_zero.mp ((hc_x.landsIn_iff_isUnit j).mp hj)
  have hxk_eq : EntireLaurent.eval (L := F₁) (x ^ 2) (w.F_laurent k) = (w.a.d y_δ : F₁)⁻¹ * c_k := by
    rw [hx2, show y_δ.1 = y_δ.1 * 1 from (mul_one _).symm, w.a.eval_of_isEquivariant (w.hF_mem k) y_δ 1,
      evalChar_one, Units.val_one, mul_one]
  have hxk_ne : EntireLaurent.eval (L := F₁) (x ^ 2) (w.F_laurent k) ≠ 0 := by
    rw [hxk_eq]; exact mul_ne_zero (inv_ne_zero (w.a.d y_δ).ne_zero) hk
  have hrf := rigidTwoFrame_eval_witness arc eA w χ₀ hsym k hk x k j hxk_ne hj_ne
  rw [hxk_eq] at hrf
  have htr : X.N_U.transition j 0 (.of F₁) ((w.u_F₁ x).left ≫ famProj arc eA) =
      EntireLaurent.eval (L := F₁) x (w.F_laurent 0) * (EntireLaurent.eval (L := F₁) x (w.F_laurent j))⁻¹ := by
    rw [hc_x.transition_eq_mul_inverse hj_ne.isUnit 0, Ring.inverse_eq_inv']
  rw [rmTwoTorsionTheta4Section_eq_on_chart X k j (.of F₁) u (by rwa [hu_p]) (by rwa [hu_ι]), hu_ι, htr,
    EntireAutomorphyFactor.rigidTwoVal]
  have hd_ne : (w.a.d y_δ : F₁) ≠ 0 := (w.a.d y_δ).ne_zero
  have hrf_solve : rmRigidTwoFrame X ((k, k), j) (.of F₁) ((w.u_F₁ x).left ≫ famProj arc eA) =
      (evalChar χ₀ x).val * (w.a.d y_δ : F₁) * (EntireLaurent.eval (L := F₁) x (w.F_laurent j)) ^ 4 / c_k ^ 4 := by
    rw [eq_div_iff (pow_ne_zero 4 hk)]
    have hmul := congrArg ((w.a.d y_δ : F₁) * ·) hrf
    dsimp only [c_k] at hmul ⊢
    calc rmRigidTwoFrame X ((k, k), j) (.of F₁) ((w.u_F₁ x).left ≫ famProj arc eA) *
            EntireLaurent.eval (L := F₁) 1 (w.F_laurent k) ^ 4
        = (w.a.d y_δ : F₁) * (rmRigidTwoFrame X ((k, k), j) (.of F₁) ((w.u_F₁ x).left ≫ famProj arc eA) *
            ((w.a.d y_δ : F₁)⁻¹ * EntireLaurent.eval (L := F₁) 1 (w.F_laurent k)) *
            EntireLaurent.eval (L := F₁) 1 (w.F_laurent k) ^ 3) := by field_simp [hd_ne]
      _ = (w.a.d y_δ : F₁) * ((evalChar χ₀ x).val * EntireLaurent.eval (L := F₁) x (w.F_laurent j) ^ 4) := hmul
      _ = _ := by ring
  rw [hrf_solve]
  dsimp only [c_k]
  field_simp [hj_ne, hk]

/-- Constructs the `2^(2g)` 2-torsion witnesses `(x2, y2)` on `G_m^g / Y` and identifies the
algebraic 2-torsion coordinate `rmE0PointFn X k` at `arcBaseMapF₁` with the rigid-analytic `E₀`. -/
theorem exists_rigidTwo_match [Fintype (RMTwoTorsionIndex P)]
    (ι_F₁ : F₁ →+* ℂ) (hι : ι_F₁.comp (algebraMap arc.E F₁) = arc.ι)
    (hM_tor : 0 < M_tor) (h2_dvd : 2 ∣ M_tor)
    (χ₀ : Fin (Module.finrank ℚ F) → ℤ)
    (hsym : ∀ y : w.u_F₁.ker, w.a.d y = w.a.d y⁻¹ * evalChar χ₀ y.1)
    (k : RMLevelIndex P e (r * r * n)) (hk : EntireLaurent.eval (L := F₁) 1 (w.F_laurent k) ≠ 0) :
    ∃ (x2 : RMTwoTorsionIndex P → Fin (Module.finrank ℚ F) → F₁ˣ)
      (y2 : RMTwoTorsionIndex P → w.u_F₁.ker),
      (∀ δ, x2 δ ^ 2 = (y2 δ).1) ∧
      (∀ q : w.u_F₁.ker ⧸ EntireAutomorphyFactor.twoCosetSubgroup w.u_F₁.ker,
        Nat.card {δ : RMTwoTorsionIndex P // QuotientGroup.mk (y2 δ) = q} = 2 ^ Module.finrank ℚ F) ∧
      (∀ δ : RMTwoTorsionIndex P, y2 δ ∈ EntireAutomorphyFactor.twoCosetSubgroup w.u_F₁.ker → y2 δ = 1) ∧
      (EntireLaurent.eval (L := F₁) 1 (w.F_laurent k)) ^ (4 * 2 ^ Module.finrank ℚ F) *
          rmE0PointFn X k (.of F₁) (arcBaseMapF₁ arc E' F₁) =
        (∏ δ : RMTwoTorsionIndex P,
          (Polynomial.X - Polynomial.C (w.a.rigidTwoVal χ₀ (w.F_laurent 0) (x2 δ) (y2 δ)))).coeff
          (2 ^ (2 * Module.finrank ℚ F) - 2 ^ Module.finrank ℚ F) := by
  classical
  have : IsMonHom (fiberGrpIso arc eA (F₁ := F₁)).hom := isMonHom_fiberGrpIso arc eA
  obtain ⟨x2, y2, hx2, ⟨h2_pow, h2_bij⟩, h_fiber, h_one⟩ :=
    exists_twoTorsion_lift arc w.toUniformizationCoreWitness ι_F₁ hι (fiberGrpIso arc eA) hM_tor h2_dvd
  refine ⟨x2, y2, hx2, h_fiber, h_one, ?_⟩
  let L₀ := (levelCoordBundle C 0).pull X.U_ab.ι
  let p₂ := (rmTwoTorsion X).structureMap
  let tF := arcBaseMapF₁ arc E' F₁
  let G_F := pullback p₂ tF
  let g := Module.finrank ℚ F
  let c_k := EntireLaurent.eval (L := F₁) 1 (w.F_laurent k)
  have htk : New.LandsIn tF (L₀.opens k) := landsIn_levelCoordBundle_of_eval_one_ne_zero arc eA w hk
  obtain ⟨W, hW, hxW, hWk, hfree⟩ := exists_free_affineOpen p₂ (rmTwoTorsion_finrank X) (New.landsIn_iff_mem.mp htk)
  have htW : New.LandsIn tF W := New.landsIn_iff_mem.mpr hxW
  have hle_k : ⊤ ≤ (pullback.fst p₂ tF) ⁻¹ᵁ (p₂ ⁻¹ᵁ L₀.opens k) := by
    rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]
    exact (pullback.snd p₂ tF).preimage_mono htk
  let φ_F : Γ(G_F, ⊤) := (pullback.fst p₂ tF).appLE (p₂ ⁻¹ᵁ L₀.opens k) ⊤ hle_k (rmTwoTorsionTheta4Section X k)
  let : Algebra F₁ Γ(G_F, ⊤) := ((Scheme.ΓSpecIso (.of F₁)).inv ≫ (pullback.snd p₂ tF).appTop).hom.toAlgebra
  have hresW := Classical.choose_spec (exists_rmE0Section X k) W hW hWk hfree
  change X.U_ab.toScheme.presheaf.map (homOfLE hWk).op (rmE0Section X k) = _ at hresW
  obtain ⟨hfree_F, hfin_F, hcp_F⟩ := pullback_charpoly_eq p₂ hW hfree
    ((rmTwoTorsion X).carrier.presheaf.map (homOfLE (p₂.preimage_mono hWk)).op (rmTwoTorsionTheta4Section X k)) tF htW
  have : Module.Free F₁ Γ(G_F, ⊤) := hfree_F; have : Module.Finite F₁ Γ(G_F, ⊤) := hfin_F
  have hlhs : rmE0PointFn X k (.of F₁) tF =
      (Algebra.lmul F₁ Γ(G_F, ⊤) φ_F).charpoly.coeff (2 ^ (2 * g) - 2 ^ g) := by
    rw [rmE0PointFn, ← New.PointFn.ofSection_map (rmE0Section X k) (homOfLE hWk).op htW, New.PointFn.ofSection_eq htW,
      hresW, ← Polynomial.coeff_map, ← hcp_F]
    exact congrArg (fun a ↦ (Algebra.lmul F₁ Γ(G_F, ⊤) a).charpoly.coeff (2 ^ (2 * g) - 2 ^ g)) (by
      rw [← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE])
  have hlift (δ : RMTwoTorsionIndex P) : ∃ u : Spec (.of F₁) ⟶ (rmTwoTorsion X).carrier,
      u ≫ p₂ = tF ∧ u ≫ (rmTwoTorsionι X).left = (w.u_F₁ (x2 δ)).left ≫ famProj arc eA := by
    let _ : GrpObj X.A_U := rmAbelianGrpObj X
    let z_δ := pushPointF₁ arc eA (𝟙_ _) (w.u_F₁ (x2 δ))
    have hz_two : (2 : ℕ) • z_δ = 0 := by
      have hsq : z_δ * z_δ = 1 := by
        dsimp only [z_δ]
        rw [← (pushPointF₁ arc eA (𝟙_ _)).map_mul, ← pow_two (w.u_F₁ (x2 δ)), h2_pow δ,
          (pushPointF₁ arc eA (𝟙_ _)).map_one]
      rw [two_nsmul]; exact hsq
    obtain ⟨u, hu⟩ := rmTwoTorsion_lift_pt' z_δ hz_two
    exact ⟨u.left, u.w.trans (Category.id_comp _),
      (congrArg Over.Hom.left hu).trans (pushPointF₁_apply_left arc eA (𝟙_ _) (w.u_F₁ (x2 δ)))⟩
  choose u hu_p hu_ι using hlift
  let pt (δ : RMTwoTorsionIndex P) : Spec (.of F₁) ⟶ G_F :=
    pullback.lift (u δ) (𝟙 _) (by rw [Category.id_comp]; exact hu_p δ)
  have hpt_inj : Function.Injective pt := fun δ₁ δ₂ hpt ↦ by
    have hu_eq : u δ₁ = u δ₂ := by
      simpa only [pt, pullback.lift_fst] using congrArg (· ≫ pullback.fst p₂ tF) hpt
    have hf_eq : (w.u_F₁ (x2 δ₁)).left ≫ famProj arc eA = (w.u_F₁ (x2 δ₂)).left ≫ famProj arc eA := by
      rw [← hu_ι δ₁, ← hu_ι δ₂, hu_eq]
    have hw_eq : w.u_F₁ (x2 δ₁) = w.u_F₁ (x2 δ₂) := famProj_comp_injective arc eA hf_eq
    exact h2_bij.1 (Subtype.ext hw_eq)
  have : IsFinite (pullback.snd p₂ tF) := MorphismProperty.of_isPullback (IsPullback.of_hasPullback p₂ tF) inferInstance
  have : Flat (pullback.snd p₂ tF) := MorphismProperty.of_isPullback (IsPullback.of_hasPullback p₂ tF) inferInstance
  have hcard : Fintype.card (RMTwoTorsionIndex P) = 2 ^ (2 * g) := by
    rw [← Nat.card_eq_fintype_card, card_rmTwoTorsionIndex P]
  obtain ⟨e_F, he_F⟩ := field_fiber_equiv_pi (pullback.snd p₂ tF) pt (fun _ ↦ pullback.lift_snd _ _ _) hpt_inj
    (fun s ↦ by rw [Scheme.Hom.finrank_pullback_snd p₂ tF s, rmTwoTorsion_finrank X, hcard])
  have he_φ : e_F φ_F = fun δ ↦ w.a.rigidTwoVal χ₀ (w.F_laurent 0) (x2 δ) (y2 δ) / c_k ^ 4 := by
    ext δ
    rw [he_F, ← New.PointFn.ofSection_eq New.landsIn_top, New.PointFn.ofSection_appLE _ hle_k _ New.landsIn_top,
      pullback.lift_fst]
    exact rmTwoTorsionTheta4Section_eval_witness arc eA w χ₀ hsym k hk (x2 δ) (y2 δ) (hx2 δ)
      (u δ) (hu_p δ) (hu_ι δ)
  have hpow_le : 2 ^ g ≤ Fintype.card (RMTwoTorsionIndex P) := by
    rw [hcard]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hE0_div : rmE0PointFn X k (.of F₁) tF =
      (∏ δ : RMTwoTorsionIndex P,
        (Polynomial.X - Polynomial.C (w.a.rigidTwoVal χ₀ (w.F_laurent 0) (x2 δ) (y2 δ)))).coeff
        (2 ^ (2 * g) - 2 ^ g) / c_k ^ (4 * 2 ^ g) := by
    rw [hlhs, ← algEquiv_lmul_charpoly e_F φ_F, he_φ, charpoly_lmul_pi, ← hcard,
      prod_X_sub_C_div_const_coeff _ (pow_ne_zero 4 hk) hpow_le, hcard, ← pow_mul]
  rw [hE0_div, mul_div_cancel₀ _ (pow_ne_zero _ hk)]

end RigidTwoMatch

end Lib.HilbertModularForms.Geometry.Engine
