module

public import Lib.AlgebraicGeometry.Degeneration.PeriodLatticeRank
public import Lib.AlgebraicGeometry.Degeneration.UniformizationPoints
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeDescent
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.TorsionUniformization
import Lib.AlgebraicGeometry.Degeneration.PeriodLattice
import Mathlib.Tactic.ApplyFun
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity

/-!
# Packaged Galois Splitting Extension for `polRange_index_le`

Constructs `PolRangeDescentExt w M`: a finite Galois extension `F₂ / F₁` equipped with a single
`NontriviallyNormedField F₂` instance, descended torus homomorphism `u_F₂` into `A_{F₂}`,
kernel `Y_{F₂}`, and `M`-torsion cardinality `M^(2g)`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry Lib.AlgebraicGeometry.Degeneration
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField Pointwise CategoryTheory.Obj CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

section DescentExt

/-- Galois splitting extension `F₂ / F₁` adjoining `M`-th roots of `w.b` and `M`-th roots of
unity, together with descended `u_F₂ : (Fin g → F₂ˣ) →* A_{F₂}(F₂)` and `M`-torsion count `M^(2g)`. -/
structure PolRangeDescentExt
    {V' E' : Type} [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [IsAdicComplete (IsLocalRing.maximalIdeal V') V'] [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    {g : ℕ} {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜] {κ : Type} [Fintype κ]
    {L_E : New.LineBundle ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).left κ}
    {M_tor : ℕ} {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
    [CharZero F₁] [Algebra E' F₁] [NormedAlgebra (DVRFrac V' E') F₁]
    (w : UniformizationPointsWitness (g := g) V' E' 𝒜 L_E M_tor F₁) (M : ℕ) where
  F₂ : Type
  [instF₂NF : NontriviallyNormedField F₂]
  [instF₂Ult : IsUltrametricDist F₂]
  [instF₂Comp : CompleteSpace F₂]
  [instF₂Char0 : CharZero F₂]
  [instF₂AlgE' : Algebra E' F₂]
  [instF₂NA : NormedAlgebra F₁ F₂]
  [instF₂Tower : IsScalarTower E' F₁ F₂]
  [instF₂FinF₁ : Module.Finite F₁ F₂]
  [instF₂GalF₁ : IsGalois F₁ F₂]
  hF₂_algMap_norm : ∀ z : F₁, ‖algebraMap F₁ F₂ z‖ = ‖z‖
  u_F₂ : (Fin g → F₂ˣ) →*
    (Over.mk (𝟙 (Spec (CommRingCat.of F₂))) ⟶
      (Over.pullback (Spec.algebraMap E' F₂)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜))
  hu_F₂_eval : ∀ (x : Fin g → F₂ˣ) (hx : ∀ i, w.r_g.ρ i ≤ ‖(x i : F₂)‖ ∧ ‖(x i : F₂)‖ ≤ w.r_g.R i),
    x ∈ torusPolyannulus F₂ g w.δ →
    (u_F₂ x).left ≫ Limits.pullback.fst ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).hom (Spec.algebraMap E' F₂) =
      Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := F₂) w.r_g x hx).toRingHom) ≫ w.u_gF₁.left ≫
        Limits.pullback.fst ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).hom (Spec.algebraMap E' F₁)
  hu_F₂_ker : u_F₂.ker = w.u_F₁.ker.map (torusMap (algebraMap F₁ F₂) g)
  hF₂_tor_card : Nat.card (torsionSubgroup ((Fin g → F₂ˣ) ⧸ u_F₂.ker) mul_comm M) = M ^ (2 * g)
  hroots_b : ∀ j i, ∃ r : F₂ˣ, r ^ M = Units.map (algebraMap F₁ F₂).toMonoidHom ((w.b j).1 i)
  hζ₂ : ∃ ζ : F₂, IsPrimitiveRoot ζ M

attribute [instance] PolRangeDescentExt.instF₂NF PolRangeDescentExt.instF₂Ult PolRangeDescentExt.instF₂Comp
  PolRangeDescentExt.instF₂Char0 PolRangeDescentExt.instF₂AlgE' PolRangeDescentExt.instF₂NA
  PolRangeDescentExt.instF₂Tower PolRangeDescentExt.instF₂FinF₁ PolRangeDescentExt.instF₂GalF₁

private structure DescentStepData
    {V' E' : Type} [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [IsAdicComplete (IsLocalRing.maximalIdeal V') V'] [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    {g : ℕ} {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜] {κ : Type} [Fintype κ]
    {L_E : New.LineBundle ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).left κ}
    {M_tor : ℕ} {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
    [CharZero F₁] [Algebra E' F₁] [NormedAlgebra (DVRFrac V' E') F₁]
    (w : UniformizationPointsWitness (g := g) V' E' 𝒜 L_E M_tor F₁) (M : ℕ) where
  F₂ : Type
  [instF₂NF : NontriviallyNormedField F₂]
  [instF₂Ult : IsUltrametricDist F₂]
  [instF₂Comp : CompleteSpace F₂]
  [instF₂Char0 : CharZero F₂]
  [instF₂AlgE' : Algebra E' F₂]
  [instF₂NA : NormedAlgebra F₁ F₂]
  [instF₂Tower : IsScalarTower E' F₁ F₂]
  [instF₂FinF₁ : Module.Finite F₁ F₂]
  [instF₂GalF₁ : IsGalois F₁ F₂]
  hF₂_algMap_norm : ∀ z : F₁, ‖algebraMap F₁ F₂ z‖ = ‖z‖
  u_F₂ : (Fin g → F₂ˣ) →*
    (Over.mk (𝟙 (Spec (CommRingCat.of F₂))) ⟶
      (Over.pullback (Spec.algebraMap E' F₂)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜))
  hu_F₂_eval : ∀ (x : Fin g → F₂ˣ) (hx : ∀ i, w.r_g.ρ i ≤ ‖(x i : F₂)‖ ∧ ‖(x i : F₂)‖ ≤ w.r_g.R i),
    x ∈ torusPolyannulus F₂ g w.δ →
    (u_F₂ x).left ≫ Limits.pullback.fst ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).hom (Spec.algebraMap E' F₂) =
      Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := F₂) w.r_g x hx).toRingHom) ≫ w.u_gF₁.left ≫
        Limits.pullback.fst ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).hom (Spec.algebraMap E' F₁)
  hu_F₂_ker : u_F₂.ker = w.u_F₁.ker.map (torusMap (algebraMap F₁ F₂) g)
  hroots_b : ∀ j i, ∃ r : F₂ˣ, r ^ M = Units.map (algebraMap F₁ F₂).toMonoidHom ((w.b j).1 i)
  hζ₂ : ∃ ζ : F₂, IsPrimitiveRoot ζ M
  hcard_roots₂ : Nat.card {ζ : F₂ˣ // ζ ^ M = 1} = M

attribute [instance] DescentStepData.instF₂NF DescentStepData.instF₂Ult DescentStepData.instF₂Comp
  DescentStepData.instF₂Char0 DescentStepData.instF₂AlgE' DescentStepData.instF₂NA
  DescentStepData.instF₂Tower DescentStepData.instF₂FinF₁ DescentStepData.instF₂GalF₁

private lemma exists_descentStepData
    {V' E' : Type} [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [IsAdicComplete (IsLocalRing.maximalIdeal V') V'] [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    {g : ℕ} {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜] {κ : Type} [Fintype κ]
    {L_E : New.LineBundle ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).left κ}
    {M_tor : ℕ} {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
    [CharZero F₁] [NormedAlgebra (DVRFrac V' E') F₁] [hfin_F₁ : Module.Finite (DVRFrac V' E') F₁]
    [Algebra E' F₁]
    [IsCommMonObj ((Over.pullback (Spec.algebraMap E' F₁)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜))]
    (w : UniformizationPointsWitness (g := g) V' E' 𝒜 L_E M_tor F₁) {M : ℕ} (hM_pos : 0 < M) :
    Nonempty (DescentStepData w M) := by
  classical
  have hπ_lt : ‖(w.π_box : F₁)‖ < 1 := by
    rw [w.hπ_box]; exact Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)
  obtain ⟨F₂, instF₂F, instF₂A, instF₂M, instF₂G, u_F₂c, hu_F₂c_eval, hu_F₂c_ker, hroots_b, hζ₂, hcard_roots₂⟩ :=
    exists_descent_raw (V' := V') (E' := E') hfin_F₁
      ((Over.pullback (Spec.algebraMap E' F₁)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜))
      w.u_gF₁ w.u_F₁ (fun j i ↦ (w.b j).1 i) w.hδ0 w.hδ1
      (uniformization_thickHomOn w) w.π_box (w.hπ_box.symm ▸ w.hq_inv_δ) hπ_lt w.hu_F₁_eval hM_pos
  have h_alg_F₁F₂ : Algebra.IsAlgebraic F₁ F₂ := Algebra.IsAlgebraic.of_finite _ _
  let instNF₂ : NormedField F₂ := spectralNorm.normedField F₁ F₂
  have : IsUltrametricDist F₂ := isUltrametricDist_spectralNorm F₁ F₂
  have : CompleteSpace F₂ := completeSpace_spectralNorm F₁ F₂
  let : NormedAlgebra F₁ F₂ := spectralNorm.normedAlgebra F₁ F₂
  let : Algebra E' F₂ := (RingHom.comp (algebraMap F₁ F₂) (algebraMap E' F₁)).toAlgebra
  have : IsScalarTower E' F₁ F₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : CharZero F₂ := ⟨fun a b h ↦ Nat.cast_injective (R := F₁) ((algebraMap F₁ F₂).injective (by simpa using h))⟩
  let A_E' := (Over.pullback (Spec.algebraMap V' E')).obj 𝒜
  let A_F₁ := (Over.pullback (Spec.algebraMap E' F₁)).obj A_E'
  have hid₂ : Spec.algebraMap F₁ F₂ ≫ Spec.algebraMap E' F₁ = Spec.algebraMap E' F₂ := by
    dsimp only [Spec.algebraMap]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let g_step₂ := (Functor.mapGrpCompIso.symm ≪≫ Functor.mapGrpNatIso (Over.pullbackCompIsoOfEq hid₂)).app (Grp.mk A_E')
  let e_F₂ : (Over.pullback (Spec.algebraMap F₁ F₂)).obj A_F₁ ≅ (Over.pullback (Spec.algebraMap E' F₂)).obj A_E' :=
    (Over.pullbackCompIsoOfEq hid₂).app A_E'
  have he_F₂_mon : IsMonHom e_F₂.hom := by
    let m : Mon.mk ((Over.pullback (Spec.algebraMap F₁ F₂)).obj A_F₁) ⟶
        Mon.mk ((Over.pullback (Spec.algebraMap E' F₂)).obj A_E') := g_step₂.hom.hom
    have hm : m.hom = e_F₂.hom := by
      simp only [m, g_step₂, e_F₂, Iso.app_hom, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
        Grp.comp', Mon.comp_hom', Functor.mapGrpCompIso_inv_app_hom_hom, Functor.mapGrpNatIso_hom_app_hom_hom]
      exact Category.id_comp _
    rw [← hm]; exact m.isMonHom_hom
  let A_F₂ := (Over.pullback (Spec.algebraMap E' F₂)).obj A_E'
  let _ : GrpObj ((Over.pullback (Spec.algebraMap F₁ F₂)).obj A_F₁) :=
    ((Over.pullback (Spec.algebraMap F₁ F₂)).mapGrp.obj (Grp.mk A_F₁)).grp
  let _ : GrpObj A_F₂ := ((Over.pullback (Spec.algebraMap E' F₂)).mapGrp.obj (Grp.mk A_E')).grp
  have he_one : (1 : Over.mk (𝟙 (Spec (CommRingCat.of F₂))) ⟶ (Over.pullback (Spec.algebraMap F₁ F₂)).obj A_F₁) ≫ e_F₂.hom = 1 := by
    change (CartesianMonoidalCategory.toUnit _ ≫ η[_]) ≫ e_F₂.hom = CartesianMonoidalCategory.toUnit _ ≫ η[_]
    rw [Category.assoc, IsMonHom.one_hom]
  have he_mul (x y : Over.mk (𝟙 (Spec (CommRingCat.of F₂))) ⟶ (Over.pullback (Spec.algebraMap F₁ F₂)).obj A_F₁) :
      (x * y) ≫ e_F₂.hom = (x ≫ e_F₂.hom) * (y ≫ e_F₂.hom) := by
    change (CartesianMonoidalCategory.lift x y ≫ μ[_]) ≫ e_F₂.hom =
      CartesianMonoidalCategory.lift (x ≫ e_F₂.hom) (y ≫ e_F₂.hom) ≫ μ[_]
    rw [Category.assoc, IsMonHom.mul_hom, ← Category.assoc]
    congr 1; apply CartesianMonoidalCategory.hom_ext <;> simp
  let postHom₂ : (Over.mk (𝟙 (Spec (CommRingCat.of F₂))) ⟶ (Over.pullback (Spec.algebraMap F₁ F₂)).obj A_F₁) →*
      (Over.mk (𝟙 (Spec (CommRingCat.of F₂))) ⟶ A_F₂) :=
    { toFun := (· ≫ e_F₂.hom), map_one' := he_one, map_mul' := he_mul }
  let u_F₂ := postHom₂.comp u_F₂c
  have hu_F₂_ker : u_F₂.ker = w.u_F₁.ker.map (torusMap (algebraMap F₁ F₂) g) := by
    have hker : u_F₂.ker = u_F₂c.ker := Subgroup.ext fun x ↦ by
      change u_F₂c x ≫ e_F₂.hom = 1 ↔ u_F₂c x = 1
      have h1_inv : (1 : Over.mk (𝟙 (Spec (CommRingCat.of F₂))) ⟶ A_F₂) ≫ e_F₂.inv = 1 := by
        rw [← he_one, Category.assoc, e_F₂.hom_inv_id, Category.comp_id]
      exact ⟨fun h ↦ by apply_fun (· ≫ e_F₂.inv) at h; simpa [h1_inv] using h, fun h ↦ by rw [h, he_one]⟩
    exact hker.trans hu_F₂c_ker
  have hu_F₂_eval : ∀ (x : Fin g → F₂ˣ) (hx : ∀ i, w.r_g.ρ i ≤ ‖(x i : F₂)‖ ∧ ‖(x i : F₂)‖ ≤ w.r_g.R i),
      x ∈ torusPolyannulus F₂ g w.δ →
      (u_F₂ x).left ≫ Limits.pullback.fst A_E'.hom (Spec.algebraMap E' F₂) =
        Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := F₂) w.r_g x hx).toRingHom) ≫ w.u_gF₁.left ≫
          Limits.pullback.fst A_E'.hom (Spec.algebraMap E' F₁) := fun x hx hxδ ↦ by
    have hcf := congrArg (fun p : Over.mk (𝟙 (Spec (CommRingCat.of F₂))) ⟶ _ ↦
      p.left ≫ Limits.pullback.fst A_F₁.hom (Spec.algebraMap F₁ F₂)) (hu_F₂c_eval x hx hxδ)
    rw [thickEvalPt_fst] at hcf
    change ((u_F₂c x).left ≫ e_F₂.hom.left) ≫ Limits.pullback.fst A_E'.hom (Spec.algebraMap E' F₂) = _
    dsimp only [e_F₂]
    rw [Category.assoc, Iso.app_hom, Over.pullbackCompIsoOfEq_hom_app_left_fst hid₂ A_E', ← Category.assoc]
    erw [hcf]; exact Category.assoc _ _ _
  let : NontriviallyNormedField F₂ :=
    { instNF₂ with
      non_trivial := by
        obtain ⟨z, hz⟩ := NontriviallyNormedField.non_trivial (α := F₁)
        exact ⟨algebraMap F₁ F₂ z, (norm_algebraMap_spectralNorm (K₁ := F₁) (F := F₂) z).symm ▸ hz⟩ }
  exact ⟨⟨F₂, fun z ↦ norm_algebraMap_spectralNorm (K₁ := F₁) (F := F₂) z, u_F₂, hu_F₂_eval,
    hu_F₂_ker, hroots_b, hζ₂, hcard_roots₂⟩⟩

theorem exists_polRangeDescentExt
    {V' E' : Type} [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [IsAdicComplete (IsLocalRing.maximalIdeal V') V'] [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    {g : ℕ} {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜] {κ : Type} [Fintype κ]
    {L_E : New.LineBundle ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).left κ}
    {M_tor : ℕ} {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
    [CharZero F₁] [NormedAlgebra (DVRFrac V' E') F₁] [Module.Finite (DVRFrac V' E') F₁] [Algebra E' F₁]
    [IsCommMonObj ((Over.pullback (Spec.algebraMap E' F₁)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜))]
    (w : UniformizationPointsWitness (g := g) V' E' 𝒜 L_E M_tor F₁) {M : ℕ} (hM_pos : 0 < M) :
    Nonempty (PolRangeDescentExt w M) := by
  classical
  obtain ⟨s⟩ := exists_descentStepData w hM_pos
  let F₂ := s.F₂
  let u_F₂ := s.u_F₂
  let b_F₂ : Fin g → u_F₂.ker := fun j ↦ ⟨torusMap (algebraMap F₁ F₂) g (w.b j).1,
    s.hu_F₂_ker ▸ Subgroup.mem_map_of_mem _ (w.b j).2⟩
  have hb_F₂_span : Subgroup.closure (Set.range fun j ↦ (b_F₂ j).1) = u_F₂.ker := by
    have hfn : (fun j ↦ (b_F₂ j).1) = (torusMap (algebraMap F₁ F₂) g) ∘ (fun j ↦ (w.b j).1) := rfl
    rw [hfn, Set.range_comp, ← MonoidHom.map_closure, w.hb_span, s.hu_F₂_ker]
  have hb_F₂_lin : LinearIndependent ℝ (fun j ↦ logNorm (b_F₂ j).1) := by
    have heq : (fun j ↦ logNorm (b_F₂ j).1) = fun j ↦ logNorm (w.b j).1 := funext fun j ↦ funext fun i ↦ by
      change -Real.log ‖algebraMap F₁ F₂ ((w.b j).1 i : F₁)‖ = -Real.log ‖((w.b j).1 i : F₁)‖
      exact congrArg (fun t ↦ -Real.log t) (s.hF₂_algMap_norm _)
    rw [heq]; exact w.hb_lin
  obtain ⟨eY₂⟩ := mulEquiv_fin_int_of_periodLattice b_F₂ hb_F₂_lin hb_F₂_span
  have hF₂_tor_card := card_torsion_of_roots hb_F₂_span eY₂ hM_pos s.hroots_b s.hζ₂ s.hcard_roots₂
  exact ⟨⟨F₂, s.hF₂_algMap_norm, u_F₂, s.hu_F₂_eval, s.hu_F₂_ker, hF₂_tor_card, s.hroots_b, s.hζ₂⟩⟩

end DescentExt

end Lib.HilbertModularForms.Geometry.Engine
