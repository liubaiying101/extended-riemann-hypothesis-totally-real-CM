module

public import Lib.AlgebraicGeometry.Degeneration.ThetaHeisenbergMatch
public import Lib.AlgebraicGeometry.Degeneration.ThetaLagrangianOrth
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeDescent
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeInterface
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.RigidTwo
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.ThetaCross
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.TorsionUniformization
import Lib.HilbertModularForms.Geometry.Engine.Compactification.ThetaShiftBase
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Heisenberg Matching and Odd/Even Cusp Dichotomy on `UniformizationPointsWitness`

Given `PolRangeIndexLeProp` and a `UniformizationPointsWitness w` attached to a purely toric RM
generic arc, assembles the torsion lifts `(x_of, y_of)`, symmetry character `χ₀`, bicharacter `c`,
Heisenberg translation data `(χ_of, c_of)`, Lagrangian orthogonality, and 2-torsion invariant `E₀`,
verifying every hypothesis of `abstract_D5_aug_dichotomy` and returning all inputs required by
`mem_rmAugCuspLocus_of_d5_dichotomy` (`Pullback`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry Lib.AlgebraicGeometry.Degeneration
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ThetaTori New.Variety
open scoped nonZeroDivisors NumberField CategoryTheory.Obj CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

section Helpers

private lemma isMonHom_inv_of_iso {𝒞 : Type*} [Category 𝒞] [CartesianMonoidalCategory 𝒞]
    {A B : 𝒞} [MonObj A] [MonObj B] (e : A ≅ B) [IsMonHom e.hom] : IsMonHom e.inv where
  one_hom := (cancel_mono e.hom).1 <| by
    rw [Category.assoc, e.inv_hom_id, Category.comp_id, IsMonHom.one_hom]
  mul_hom := (cancel_mono e.hom).1 <| by
    rw [Category.assoc, e.inv_hom_id, Category.comp_id, Category.assoc, IsMonHom.mul_hom e.hom,
      ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, e.inv_hom_id,
      MonoidalCategory.id_tensorHom_id, Category.id_comp]

private lemma thetaTranslate_zero {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {g : ℕ} (x : Fin g → Kˣ) (χ : Fin g → ℤ) (c : Kˣ) :
    thetaTranslate x χ c (0 : EntireLaurent K g) = 0 := by
  ext m; simp [thetaTranslate_coeff]

private lemma thetaTranslate_smul' {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {g : ℕ} (x : Fin g → Kˣ) (χ : Fin g → ℤ) (c : Kˣ) (r : K) (f : EntireLaurent K g) :
    thetaTranslate x χ c (r • f) = r • thetaTranslate x χ c f := by
  ext m; simp [thetaTranslate_coeff]; ring

private lemma thetaTranslate_ne_zero {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {g : ℕ} (x : Fin g → Kˣ) (χ : Fin g → ℤ) (c : Kˣ) {f : EntireLaurent K g} (hf : f ≠ 0) :
    thetaTranslate x χ c f ≠ 0 := by
  intro h0
  obtain ⟨m, hm⟩ : ∃ m : Fin g → ℤ, f.coeff m ≠ 0 := by
    by_contra! h; exact hf (EntireLaurent.ext h)
  have hc := congrArg (fun p : EntireLaurent K g ↦ p.coeff (m + χ)) h0
  rw [thetaTranslate_coeff_add, EntireLaurent.zero_coeff] at hc
  exact mul_ne_zero (mul_ne_zero c.ne_zero (Units.ne_zero _)) hm hc

private lemma eval_zero_imp_span_ne_top {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {g : ℕ} {r : PolyannulusRadii g}
    {κ : Type*} {f : κ → Polyannulus K g r} (hf : ∀ i, f i = 0) :
    Ideal.span (Set.range f) ≠ ⊤ := by
  intro htop
  have hle : Ideal.span (Set.range f) ≤ ⊥ := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; simp [hf i])
  have h1 : (1 : Polyannulus K g r) = 0 := Ideal.mem_bot.mp (hle (htop ▸ Submodule.mem_top))
  have hc := congrArg (fun p : Polyannulus K g r ↦ p.coeff 0) h1
  change (if (0 : Fin g → ℤ) = 0 then (1 : K) else 0) = 0 at hc
  simp at hc

end Helpers

section ThetaMatch

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  [Fintype (RMLevelIndex P e (r * r * n))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
  {X : RMConcreteFamily P he hn hr hr1 i ιO C} {w₀ : C.scheme.left}

omit [Fintype (RMLevelIndex P e (r * r * n))] in
private lemma dualLevel_add_eq_mul_fiber {S' : Scheme.{0}} (b : S' ⟶ X.U_ab.toScheme)
    (a₁ a₂ : 𝟙_ (Over S') ⟶ X.fiber b) :
    let _ : GrpObj X.A_U := rmAbelianGrpObj X
    let _ : GrpObj (X.fiber b) := Functor.grpObjObj
    a₁ + a₂ = a₁ * a₂ := by
  dsimp only
  let _ : GrpObj X.A_U := rmAbelianGrpObj X
  let _ : IsCommMonObj X.A_U := ⟨IsCommAddMonObj.add_comm (X := X.A_U)⟩
  let _ : GrpObj (X.fiber b) := Functor.grpObjObj
  let gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) b
  let G : Grp (Over X.U_ab.toScheme) := ⟨X.A_U⟩
  let q := TauCeti.GroupScheme.baseChangePointMulEquiv b G (𝟙_ _)
  have h_eq (a : 𝟙_ (Over S') ⟶ X.fiber b) :
      gbc.pointEquiv a = q (a : 𝟙_ (Over S') ⟶ ((Over.pullback b).mapGrp.obj G).X) :=
    Over.OverMorphism.ext <| by
      rw [gbc.pointEquiv_apply, Over.comp_left]
      exact (TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left b G (𝟙_ _)
        (a : 𝟙_ (Over S') ⟶ ((Over.pullback b).mapGrp.obj G).X)).symm
  refine gbc.pointEquiv.injective ?_
  rw [map_add, h_eq, h_eq, h_eq]
  exact (map_mul q (a₁ : 𝟙_ (Over S') ⟶ ((Over.pullback b).mapGrp.obj G).X)
    (a₂ : 𝟙_ (Over S') ⟶ ((Over.pullback b).mapGrp.obj G).X)).symm

omit [Fintype (RMLevelIndex P e (r * r * n))] in
private lemma dualLevel_zero_eq_one_fiber {S' : Scheme.{0}} (b : S' ⟶ X.U_ab.toScheme) :
    let _ : GrpObj X.A_U := rmAbelianGrpObj X
    let _ : GrpObj (X.fiber b) := Functor.grpObjObj
    (0 : 𝟙_ (Over S') ⟶ X.fiber b) = (1 : 𝟙_ (Over S') ⟶ X.fiber b) := by
  dsimp only
  let _ : GrpObj X.A_U := rmAbelianGrpObj X
  let _ : IsCommMonObj X.A_U := ⟨IsCommAddMonObj.add_comm (X := X.A_U)⟩
  let _ : GrpObj (X.fiber b) := Functor.grpObjObj
  let gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) b
  let G : Grp (Over X.U_ab.toScheme) := ⟨X.A_U⟩
  let q := TauCeti.GroupScheme.baseChangePointMulEquiv b G (𝟙_ _)
  have h_eq (a : 𝟙_ (Over S') ⟶ X.fiber b) :
      gbc.pointEquiv a = q (a : 𝟙_ (Over S') ⟶ ((Over.pullback b).mapGrp.obj G).X) :=
    Over.OverMorphism.ext <| by
      rw [gbc.pointEquiv_apply, Over.comp_left]
      exact (TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left b G (𝟙_ _)
        (a : 𝟙_ (Over S') ⟶ ((Over.pullback b).mapGrp.obj G).X)).symm
  refine gbc.pointEquiv.injective ?_
  rw [map_zero, h_eq]
  exact (q.map_one).symm

/-- Given `PolRangeIndexLeProp` and a `UniformizationPointsWitness w`, constructs all coordinate
matching data and proves the odd/even norm dichotomy required by `mem_rmAugCuspLocus_of_d5_dichotomy`. -/
theorem d5_witness_dichotomy
    (hPolRange : PolRangeIndexLeProp)
    (arc : RMGenericArc X w₀)
    {V' E' : Type} [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [IsAdicComplete (IsLocalRing.maximalIdeal V') V']
    [Field E'] [Algebra V' E'] [IsFractionRing V' E'] [Algebra arc.E E']
    {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜]
    (eA : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅
      (arc.abelianVariety.baseChange E').toOver)
    [IsMonHom eA.hom]
    {M_tor : ℕ} {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
    [CharZero F₁] [NormedAlgebra (DVRFrac V' E') F₁] [Module.Finite (DVRFrac V' E') F₁]
    [Algebra E' F₁] [Algebra arc.E F₁] [IsScalarTower arc.E E' F₁]
    [IsCommMonObj ((Over.pullback (Spec.algebraMap E' F₁)).obj
      ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜))]
    (w : UniformizationPointsWitness (g := Module.finrank ℚ F) V' E' 𝒜
      (X.N_U.pull (genericFibreToFamily arc eA)) M_tor F₁)
    (ι_F₁ : F₁ →+* ℂ) (hι : ι_F₁.comp (algebraMap arc.E F₁) = arc.ι)
    (hM_tor : 0 < M_tor) (h2_dvd : 2 ∣ M_tor)
    (hT_dvd : Fintype.card (RMLevelIndex P e (r * r * n)) ∣ M_tor) :
    ∃ (k : RMLevelIndex P e (r * r * n))
      (_ : New.LandsIn (arcBaseMapF₁ arc E' F₁) (((levelCoordBundle C 0).pull X.U_ab.ι).opens k))
      (E₀ : F₁) (Θ : RMLevelIndex P e (r * r * n) → F₁)
      (v : RMLevelIndex P e (r * r * n) ⊕ Unit → F₁) (c₀ : F₁ˣ),
      (∀ s, v (Sum.inl s) = (c₀ : F₁) *
        (((levelCoordBundle C 0).pull X.U_ab.ι).transition k s (.of F₁) (arcBaseMapF₁ arc E' F₁) ^
          (4 * 2 ^ Module.finrank ℚ F))) ∧
      (v (Sum.inr ()) = (c₀ : F₁) * rmE0PointFn X k (.of F₁) (arcBaseMapF₁ arc E' F₁)) ∧
      (∀ s, v (Sum.inl s) = Θ s) ∧
      (v (Sum.inr ()) = E₀ ∨ v (Sum.inr ()) = (-1 : F₁) ^ (2 ^ Module.finrank ℚ F) * E₀) ∧
      ((E₀ ≠ 0 ∧ ∀ s, ‖Θ s‖ < ‖E₀‖) ∨
        (Θ 0 ≠ 0 ∧ ∃ H : AddSubgroup (RMLevelIndex P e (r * r * n)), H ≠ ⊤ ∧
          (∀ s, s ∉ H → ‖Θ s‖ < ‖Θ 0‖) ∧
          (∀ s, s ∈ H → ‖Θ s‖ = ‖Θ 0‖ ∧
            ‖(Θ s / Θ 0) ^ (2 * Fintype.card (RMLevelIndex P e (r * r * n))) - 1‖ < 1) ∧
          (‖E₀‖ = ‖Θ 0‖ ∧
            ‖(E₀ / Θ 0) ^ (8 * Fintype.card (RMLevelIndex P e (r * r * n))) - 1‖ < 1))) := by
  classical
  let g := Module.finrank ℚ F
  let T := RMLevelIndex P e (r * r * n)
  let Lg := rmLagrangian P he hn r
  let d₀ := (r * r * n) ^ g * polDegree P e
  let tF := arcBaseMapF₁ arc E' F₁
  let A_F₁ := (Over.pullback (Spec.algebraMap E' F₁)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜)
  let _ : CommGrpObj A_F₁ := CommGrpObj.mk
  let B_F₁ := ((Over.pullback tF).mapGrp.obj { X := X.A_U, grp := rmAbelianGrpObj X }).X
  let eF := fiberGrpIso arc eA (F₁ := F₁)
  have : IsMonHom eF.hom := isMonHom_fiberGrpIso arc eA
  have : IsMonHom eF.inv := isMonHom_inv_of_iso eF
  have : Finite (RMTwoTorsionIndex P) := finite_rmTwoTorsionIndex P
  let _ : Fintype (RMTwoTorsionIndex P) := Fintype.ofFinite _
  let _ : Fintype Lg := Fintype.ofFinite _
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hd0_odd : Odd d₀ := ((hr.mul hr).mul hn).pow.mul (odd_polDegree_of_isOddPolChoice he)
  have hT_card : Fintype.card T = d₀ * d₀ := by
    rw [← Nat.card_eq_fintype_card, card_rmLevelIndex P he hN0, sq]
  have hT_odd : Odd (Fintype.card T) := hT_card ▸ hd0_odd.mul hd0_odd
  have hr_dvd : r ∣ d₀ :=
    dvd_mul_of_dvd_left ((dvd_mul_of_dvd_left (dvd_mul_right r r) n).trans
      (dvd_pow_self _ (Module.finrank_pos (R := ℚ) (M := F)).ne')) _
  let gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) tF
  let η_fib : T →+ (𝟙_ (Over (Spec (.of F₁))) ⟶ X.fiber tF) :=
    gbc.pullSection.toAddMonoidHom.comp X.dualLevelSections
  let ηB (s : T) : 𝟙_ (Over (Spec (.of F₁))) ⟶ B_F₁ := η_fib s
  have hηB_zero : ηB 0 = 1 := by
    change η_fib 0 = (1 : 𝟙_ _ ⟶ B_F₁)
    rw [map_zero]
    exact dualLevel_zero_eq_one_fiber (X := X) tF
  have hηB_add (s₁ s₂ : T) : ηB (s₁ + s₂) = ηB s₁ * ηB s₂ := by
    change η_fib (s₁ + s₂) = ηB s₁ * ηB s₂
    rw [map_add]
    exact dualLevel_add_eq_mul_fiber (X := X) tF (η_fib s₁) (η_fib s₂)
  let η_F₁ : T →+ Additive (Over.mk (𝟙 (Spec (.of F₁))) ⟶ A_F₁) :=
    { toFun := fun s ↦ Additive.ofMul (ηB s ≫ eF.inv)
      map_zero' := by
        change Additive.ofMul (ηB 0 ≫ eF.inv) = Additive.ofMul 1
        rw [hηB_zero]; congr 1
        simp only [Hom.one_def, Category.assoc, IsMonHom.one_hom]
      map_add' := fun s₁ s₂ ↦ by
        change Additive.ofMul (ηB (s₁ + s₂) ≫ eF.inv) =
          Additive.ofMul ((ηB s₁ ≫ eF.inv) * (ηB s₂ ≫ eF.inv))
        rw [hηB_add s₁ s₂]; congr 1
        rw [Hom.mul_def, Hom.mul_def, Category.assoc, IsMonHom.mul_hom eF.inv, ← Category.assoc,
          show lift (ηB s₁) (ηB s₂) ≫ (eF.inv ⊗ₘ eF.inv) =
            lift (ηB s₁ ≫ eF.inv) (ηB s₂ ≫ eF.inv) by ext <;> simp] }
  have hη_inj : Function.Injective η_F₁ := dualLevelSectionsF₁_injective arc ι_F₁ hι eF
  obtain ⟨x_of, y_of, hx_u, hx_pow, hux_inj⟩ :=
    exists_torsion_lift arc w.toUniformizationCoreWitness ι_F₁ hι eF hM_tor hT_dvd η_F₁ hη_inj
  have hx_push (s : T) : (w.u_F₁ (x_of s)).left ≫ famProj arc eA = tF ≫ (X.dualLevelSections s).left := by
    let fstB : B_F₁.left ⟶ X.A_U.left := Limits.pullback.fst X.A_U.hom tF
    have h1 : (w.u_F₁ (x_of s)).left ≫ famProj arc eA =
        ((ηB s).left ≫ eF.inv.left) ≫ (eF.hom.left ≫ fstB) := by
      rw [hx_u s, ← fiberGrpIso_hom_left_fst arc eA]; rfl
    rw [h1, ← Category.assoc, Category.assoc (ηB s).left, ← Over.comp_left, eF.inv_hom_id,
      Over.id_left, Category.comp_id]
    exact gbc.pullSection_comp (X.dualLevelSections s)
  obtain ⟨χ₀, ε, hF_neg, hsym⟩ := witness_exists_sym_and_even arc eA w ι_F₁ hι
  obtain ⟨c, χ_of, c_of, hc_swap, hc_sum, hθ_shift, hcompat⟩ :=
    witness_exists_bichar_and_shift arc eA w ι_F₁ hι x_of hx_push
  have hθ0_even : ∃ ε' : F₁ˣ, invertLaurent χ₀ (w.F_laurent 0) = (ε' : F₁) • w.F_laurent 0 :=
    ⟨ε⁻¹, by
      have h0 := hF_neg 0; rw [neg_zero] at h0
      conv_rhs => rw [h0]
      rw [smul_smul, Units.inv_mul, one_smul]⟩
  have hθ0_ne : w.F_laurent 0 ≠ 0 := fun h0 ↦ by
    have hall (s : T) : w.F_laurent s = 0 := by
      have hs := hθ_shift s 0
      rw [add_zero, (c s).map_zero_eq_one, one_smul, h0, thetaTranslate_zero] at hs
      exact hs.symm
    exact eval_zero_imp_span_ne_top (fun s ↦ by rw [hall s, map_zero]) (w.hF_span 1 le_rfl)
  have hθs_ne (s : T) : w.F_laurent s ≠ 0 := by
    have hs := hθ_shift s 0
    rw [add_zero, (c s).map_zero_eq_one, one_smul] at hs
    rw [← hs]; exact thetaTranslate_ne_zero _ _ _ hθ0_ne
  have hφ_pow (s : T) : w.a.φ (y_of s) = (Fintype.card T : ℤ) • χ_of s :=
    sub_eq_zero.mp <| evalChar_eq_one_on_ker_imp_zero w.isPeriodLattice_ker fun y ↦ by
      rw [evalChar_sub, evalChar_zsmul, w.a.pairing_symm (y_of s) y, ← hx_pow s,
        evalChar_pow, hcompat s y, zpow_natCast, mul_inv_cancel]
  have hχ_add (s₁ s₂ : T) : χ_of (s₁ + s₂) - (χ_of s₁ + χ_of s₂) ∈ w.a.polRange := by
    have hker : x_of (s₁ + s₂) * (x_of s₁ * x_of s₂)⁻¹ ∈ w.u_F₁.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, hx_u (s₁ + s₂), hx_u s₁, hx_u s₂,
        map_add, toMul_add, mul_inv_cancel]
    let y : w.u_F₁.ker := ⟨x_of (s₁ + s₂) * (x_of s₁ * x_of s₂)⁻¹, hker⟩
    refine w.a.mem_polRange.mpr ⟨y, (sub_eq_zero.mp <|
      evalChar_eq_one_on_ker_imp_zero w.isPeriodLattice_ker fun z ↦ by
        rw [evalChar_sub, evalChar_sub, evalChar_add, w.a.pairing_symm y z, hcompat (s₁ + s₂) z,
          hcompat s₁ z, hcompat s₂ z, show y.1 = x_of (s₁ + s₂) * (x_of s₁ * x_of s₂)⁻¹ from rfl,
          evalChar_mul, evalChar_inv, evalChar_mul, mul_inv_cancel]).symm⟩
  let c' (s : T) : AddChar T F₁ :=
    AddChar.mk (fun t ↦ c s (-t)) (by rw [neg_zero, (c s).map_zero_eq_one])
      (fun t₁ t₂ ↦ by rw [neg_add, (c s).map_add_eq_mul])
  have hc'_swap (s t : T) : c' s (-t) = c' t s := by
    change c s (- -t) = c t (-s); rw [neg_neg, hc_swap t s]
  have hc'_sum (s : T) (hs : s ∉ Lg) : ∑ l : Lg, c' s l.1 ^ 2 = 0 := by
    let eLg : Lg ≃ Lg :=
      ⟨fun l ↦ ⟨-l.1, Lg.neg_mem l.2⟩, fun l ↦ ⟨-l.1, Lg.neg_mem l.2⟩,
        fun l ↦ Subtype.ext (neg_neg l.1), fun l ↦ Subtype.ext (neg_neg l.1)⟩
    exact (Fintype.sum_equiv eLg _ (fun l : Lg ↦ c s l.1 ^ 2) fun _ ↦ rfl).trans (hc_sum s hs)
  have h_comm (s₁ s₂ : T) :
      (evalChar (χ_of s₁) (x_of s₂) * (evalChar (χ_of s₂) (x_of s₁))⁻¹).val = c' s₁ (2 • s₂) := by
    have htc := thetaTranslate_commutator (x_of s₂) (x_of s₁) (χ_of s₂) (χ_of s₁) (c_of s₂) (c_of s₁) (w.F_laurent 0)
    have h12 : thetaTranslate (x_of s₂) (χ_of s₂) (c_of s₂)
        (thetaTranslate (x_of s₁) (χ_of s₁) (c_of s₁) (w.F_laurent 0)) =
        (c s₂ s₁ : F₁) • w.F_laurent (s₁ + s₂) := by
      rw [hθ_shift s₁ 0, add_zero, (c s₁).map_zero_eq_one, one_smul, hθ_shift s₂ s₁, add_comm s₂ s₁]
    have h21 : thetaTranslate (x_of s₁) (χ_of s₁) (c_of s₁)
        (thetaTranslate (x_of s₂) (χ_of s₂) (c_of s₂) (w.F_laurent 0)) =
        (c s₁ s₂ : F₁) • w.F_laurent (s₁ + s₂) := by
      rw [hθ_shift s₂ 0, add_zero, (c s₂).map_zero_eq_one, one_smul, hθ_shift s₁ s₂]
    rw [h12, h21, smul_smul] at htc
    obtain ⟨m₀, hm₀⟩ : ∃ m₀ : Fin g → ℤ, (w.F_laurent (s₁ + s₂)).coeff m₀ ≠ 0 := by
      by_contra! h; exact hθs_ne (s₁ + s₂) (EntireLaurent.ext h)
    have hcoeff := congrArg (fun p : EntireLaurent F₁ g ↦ p.coeff m₀) htc
    rw [EntireLaurent.smul_coeff, EntireLaurent.smul_coeff] at hcoeff
    have hsc : c s₂ s₁ =
        (evalChar (χ_of s₁) (x_of s₂) * (evalChar (χ_of s₂) (x_of s₁))⁻¹).val * c s₁ s₂ :=
      mul_right_cancel₀ hm₀ hcoeff
    have hinv : c s₁ s₂ * c s₁ (-s₂) = 1 := by
      rw [← (c s₁).map_add_eq_mul, add_neg_cancel, (c s₁).map_zero_eq_one]
    have hcs_ne : c s₁ s₂ ≠ 0 := left_ne_zero_of_mul_eq_one hinv
    have h_eq := congrArg (· * c s₁ (-s₂)) hsc
    rw [mul_assoc _ (c s₁ s₂) (c s₁ (-s₂)), hinv, mul_one] at h_eq
    rw [← h_eq, ← hc_swap s₁ s₂, ← (c s₁).map_add_eq_mul]
    change c s₁ (-s₂ + -s₂) = c s₁ (-(2 • s₂))
    rw [two_nsmul, neg_add]
  have hx_inj (s₁ s₂ : T) (h : x_of s₁ * (x_of s₂)⁻¹ ∈ w.u_F₁.ker) : s₁ = s₂ := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at h
    exact hux_inj h
  obtain ⟨⟨x_tor, hx_tor_def, hx_tor_inj⟩, hH_le, hd_le_pol⟩ :=
    torsion_polRange_bounds P he hn hr w.a w.ha_ample x_of χ_of c' hx_inj hcompat hχ_add hc'_swap hc'_sum h_comm
  have hpol_le : Nat.card ((Fin g → ℤ) ⧸ w.a.polRange) ≤ d₀ := hPolRange arc eA w ι_F₁ hι hM_tor
  have hd_eq : d₀ = Nat.card ((Fin g → ℤ) ⧸ w.a.polRange) := le_antisymm hd_le_pol hpol_le
  let H_tor := torPolRangeSubgroup w.a χ_of hχ_add
  have hHtor_card : Nat.card H_tor = d₀ := by
    let ψ_pol : T →+ ((Fin g → ℤ) ⧸ w.a.polRange) :=
      { toFun := fun s ↦ QuotientAddGroup.mk (χ_of s)
        map_zero' := (QuotientAddGroup.eq_zero_iff _).mpr H_tor.zero_mem
        map_add' := fun s₁ s₂ ↦ by
          rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq,
            show -χ_of (s₁ + s₂) + (χ_of s₁ + χ_of s₂) = -(χ_of (s₁ + s₂) - (χ_of s₁ + χ_of s₂)) by abel]
          exact w.a.polRange.neg_mem (hχ_add s₁ s₂) }
    have hψ_ker : ψ_pol.ker = H_tor := by ext s; exact QuotientAddGroup.eq_zero_iff _
    have : Finite ((Fin g → ℤ) ⧸ w.a.polRange) := w.a.finite_quotient_polRange w.ha_ample.1 w.ha_ample.2.1
    have hT_eq : d₀ * d₀ = Nat.card ψ_pol.range * Nat.card H_tor := by
      rw [← hT_card, ← Nat.card_eq_fintype_card, ← H_tor.index_mul_card, AddSubgroup.index_eq_card,
        ← hψ_ker, ← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange ψ_pol).toEquiv]
    have hrng : Nat.card ψ_pol.range ≤ d₀ :=
      (Nat.card_le_card_of_injective _ Subtype.val_injective).trans_eq hd_eq.symm
    have hd0_pos : 0 < d₀ := hd0_odd.pos
    nlinarith
  have hθ_Lg : ∀ l ∈ Lg, w.F_laurent l = w.F_laurent 0 :=
    witness_F_laurent_eq_zero_of_mem_lagrangian arc eA w
  have h_comm_Lg (l₁ l₂ : Lg) : evalChar (χ_of l₂.1) (x_of l₁.1) = evalChar (χ_of l₁.1) (x_of l₂.1) := by
    have hfix (l : Lg) : thetaTranslate (x_of l.1) (χ_of l.1) (c_of l.1) (w.F_laurent 0) = w.F_laurent 0 := by
      have hs := hθ_shift l.1 0
      rw [add_zero, (c l.1).map_zero_eq_one, one_smul, hθ_Lg l.1 l.2] at hs
      exact hs
    exact evalChar_comm_eq_of_thetaTranslate_comm hθ0_ne (by rw [hfix l₂, hfix l₁, hfix l₂])
  have h_orth := lagrangian_orth_of_commutator_eq w.ha_ample Lg H_tor hd_eq
    (card_rmLagrangian P he hn hr) hHtor_card x_of χ_of hcompat hχ_add (fun _ ↦ Iff.rfl)
    x_tor hx_tor_def hx_tor_inj h_comm_Lg
  let L₀ := (levelCoordBundle C 0).pull X.U_ab.ι
  obtain ⟨k, htk⟩ := L₀.exists_landsIn tF
  have hk : EntireLaurent.eval (L := F₁) 1 (w.F_laurent k) ≠ 0 :=
    ((L0_isHomogeneousCoords_of_witness arc eA w).landsIn_iff_isUnit k).mp htk |>.ne_zero
  obtain ⟨x2, y2, hx2, h_fiber, h_one, hE0_match⟩ :=
    exists_rigidTwo_match arc eA w ι_F₁ hι hM_tor h2_dvd χ₀ hsym k hk
  have hcard2 : Fintype.card (RMTwoTorsionIndex P) = 2 ^ (2 * g) := by
    rw [← Nat.card_eq_fintype_card, card_rmTwoTorsionIndex P]
  let θ : T → ThetaSpace w.a := fun s ↦ ⟨w.F_laurent s, w.hF_mem s⟩
  have hdich := abstract_D5_aug_dichotomy w.ha_ample χ₀ hsym (hd_eq ▸ hd0_odd) hT_odd hd_eq hT_card
    hr1 hr_dvd Lg H_tor (card_rmLagrangian P he hn hr)
    (fun t ht ↦ mem_rmLagrangian_of_nsmul_eq_zero P he hn hr t ht)
    c x_of χ_of c_of y_of (fun _ ↦ Iff.rfl) hHtor_card hcompat hx_pow hφ_pow hχ_add
    θ hθ0_ne (fun l hl ↦ Subtype.ext (hθ_Lg l hl)) hθ_shift hθ0_even h_orth
    hcard2 x2 y2 hx2 h_fiber h_one
  let E₀ : F₁ := (∏ δ : RMTwoTorsionIndex P,
    (Polynomial.X - Polynomial.C (w.a.rigidTwoVal χ₀ (w.F_laurent 0) (x2 δ) (y2 δ)))).coeff
    (2 ^ (2 * g) - 2 ^ g)
  let Θ : T → F₁ := fun s ↦ (EntireLaurent.eval (L := F₁) 1 (w.F_laurent s)) ^ (4 * 2 ^ g)
  let c₀ : F₁ˣ := Units.mk0 ((EntireLaurent.eval (L := F₁) 1 (w.F_laurent k)) ^ (4 * 2 ^ g))
    (pow_ne_zero _ hk)
  let v : T ⊕ Unit → F₁ := fun j ↦ match j with | Sum.inl s => Θ s | Sum.inr () => E₀
  refine ⟨k, htk, E₀, Θ, v, c₀, fun s ↦ ?_, hE0_match.symm, fun _ ↦ rfl, Or.inl rfl, hdich⟩
  have htr := (L0_isHomogeneousCoords_of_witness arc eA w).transition_eq_mul_inverse hk.isUnit s
  rw [htr, Ring.inverse_eq_inv', mul_pow, inv_pow]
  change (EntireLaurent.eval (L := F₁) 1 (w.F_laurent s)) ^ (4 * 2 ^ g) =
    (EntireLaurent.eval (L := F₁) 1 (w.F_laurent k)) ^ (4 * 2 ^ g) *
      ((EntireLaurent.eval (L := F₁) 1 (w.F_laurent s)) ^ (4 * 2 ^ g) *
        ((EntireLaurent.eval (L := F₁) 1 (w.F_laurent k)) ^ (4 * 2 ^ g))⁻¹)
  field_simp [hk]

end ThetaMatch

end Lib.HilbertModularForms.Geometry.Engine
