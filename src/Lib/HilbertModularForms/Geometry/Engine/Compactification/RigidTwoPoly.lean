module

public import Lib.AlgebraicGeometry.Degeneration.ThetaLagrangianOrth
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.RigidTwoBase
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Symmetric-Box Gluing of the Rigidified `[2]^*`-Frame Unit

Pulls back `rmRigidTwoFrame X` along `w.u_symm N` on each symmetric box `symmBox q N` and glues
over the chart cover of `rmTwoPullBundle X` to construct a unit
`u : (Polyannulus F₁ g (symmBox q N))ˣ` matching `rmRigidTwoFrame X` at all points of `symmBox q N`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry Lib.AlgebraicGeometry.Degeneration
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField CategoryTheory.Obj CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

section Helpers

private lemma isRegularOn_ringInverse {S : Scheme.{0}} {W : S.Opens} {f : New.PointFn S}
    (hf : f.IsRegularOn W) (hu : ∀ (A : CommRingCat) (t : Spec A ⟶ S), New.LandsIn t W → IsUnit (f A t)) :
    New.PointFn.IsRegularOn (fun A t ↦ Ring.inverse (f A t)) W := by
  intro A B φ t ht
  dsimp only
  have huA := hu A t ht
  have hfφ : f B (Spec.map φ ≫ t) = φ.hom (f A t) := hf φ t ht
  rw [hfφ, ← huA.unit_spec, show φ.hom (huA.unit : A) = (Units.map φ.hom.toMonoidHom huA.unit : B) from rfl,
    Ring.inverse_unit, Ring.inverse_unit]
  rfl

private lemma toPolyannulus_powTwoLaurent_eq_symmSq
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {g : ℕ} (N : ℕ) (f : EntireLaurent K g) :
    symmSqAlgHom hq0 hq1 N (f.toPolyannulus (symmBox q hq0 hq1 g (2 * N))) =
      (powTwoLaurent f).toPolyannulus (symmBox q hq0 hq1 g N) := by
  classical
  refine Polyannulus.ext fun m ↦ ?_
  change (if _h : ∀ i, 2 ∣ m i then f.coeff (fun i ↦ m i / 2) else 0) =
    if ∀ i : Fin g, (2 : ℤ) ∣ m i then f.coeff (fun i ↦ m i / 2) else 0
  split_ifs <;> rfl

end Helpers

section RigidTwoPoly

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
  [CharZero F₁] [Algebra E' F₁] [NormedAlgebra (DVRFrac V' E') F₁]
  (w : UniformizationPointsWitness (g := Module.finrank ℚ F) V' E' 𝒜
    (X.N_U.pull (genericFibreToFamily arc eA)) M_tor F₁)

private lemma symm_comp_mul2 (N : ℕ) (hN : 1 ≤ N) :
    let hq0 := Real.rpow_pos_of_pos w.hϖ0 (1 / (w.m_rat : ℝ))
    let hq1 := Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)
    ((w.u_symm N hN).left ≫ famProj arc eA (F₁ := F₁)) ≫ ((2 : ℕ) • 𝟙 X.A_U).left =
      Spec.map (CommRingCat.ofHom (symmSqAlgHom hq0 hq1 N).toRingHom) ≫
        (w.u_symm (2 * N) (by omega)).left ≫ famProj arc eA (F₁ := F₁) := by
  intro hq0 hq1
  let _ : GrpObj X.A_U := rmAbelianGrpObj X
  let A_F₁ := (Over.pullback (Spec.algebraMap E' F₁)).obj
    ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜)
  let T_N := Over.mk (Spec.algebraMap F₁
    (Polyannulus F₁ (Module.finrank ℚ F) (symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) hq0 hq1 _ N)))
  have h2_self : w.u_symm N hN ≫ (𝟙 A_F₁ * 𝟙 A_F₁) = w.u_symm N hN * w.u_symm N hN := by
    change w.u_symm N hN ≫ (CartesianMonoidalCategory.lift (𝟙 A_F₁) (𝟙 A_F₁) ≫ μ[A_F₁]) = _
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id]; rfl
  have hpush := congrArg Over.Hom.left
    ((pushPointF₁ arc eA T_N).map_mul (w.u_symm N hN) (w.u_symm N hN))
  rw [pushPointF₁_apply_left, ← h2_self, ← w.hu_symm_double N hN] at hpush
  have hrhs : (pushPointF₁ arc eA T_N (w.u_symm N hN) * pushPointF₁ arc eA T_N (w.u_symm N hN)).left =
      ((w.u_symm N hN).left ≫ famProj arc eA (F₁ := F₁)) ≫ ((2 : ℕ) • 𝟙 X.A_U).left := by
    let p : (Over.map (arcBaseMapF₁ arc E' F₁)).obj T_N ⟶ X.A_U :=
      pushPointF₁ arc eA T_N (w.u_symm N hN)
    have hp : (p * p : (Over.map (arcBaseMapF₁ arc E' F₁)).obj T_N ⟶ X.A_U) =
        p ≫ ((2 : ℕ) • 𝟙 X.A_U) := by
      change p + p = p ≫ ((2 : ℕ) • 𝟙 X.A_U)
      rw [AddMonObj.comp_nsmul, Category.comp_id, two_nsmul]
    rw [congrArg Over.Hom.left hp, Over.comp_left, pushPointF₁_apply_left]
  rw [hrhs] at hpush
  simpa only [Over.comp_left, Lib.AlgebraicGeometry.Degeneration.specOver, Over.homMk_left,
    Category.assoc] using hpush.symm

/-- Glued unit on `Polyannulus F₁ g (symmBox q N)` matching `rmRigidTwoFrame X` at all points. -/
theorem exists_polyUnit_rigidTwo (k : RMLevelIndex P e (r * r * n))
    (hk : EntireLaurent.eval (L := F₁) 1 (w.F_laurent k) ≠ 0) (N : ℕ) (hN : 1 ≤ N) :
    let hq0 := Real.rpow_pos_of_pos w.hϖ0 (1 / (w.m_rat : ℝ))
    let hq1 := Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)
    let r_N := symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) hq0 hq1 (Module.finrank ℚ F) N
    ∃ u : (Polyannulus F₁ (Module.finrank ℚ F) r_N)ˣ,
      ∀ (x : Fin (Module.finrank ℚ F) → F₁ˣ)
        (hx : ∀ i, r_N.ρ i ≤ ‖(x i : F₁)‖ ∧ ‖(x i : F₁)‖ ≤ r_N.R i)
        (j₁ j₃ : RMLevelIndex P e (r * r * n)),
        EntireLaurent.eval (L := F₁) (x ^ 2) (w.F_laurent j₁) ≠ 0 →
        EntireLaurent.eval (L := F₁) x (w.F_laurent j₃) ≠ 0 →
        Polyannulus.eval (L := F₁) r_N x hx (u : Polyannulus F₁ _ r_N) *
            (rmRigidTwoFrame X ((j₁, k), j₃) (.of F₁) ((w.u_F₁ x).left ≫ famProj arc eA) *
              EntireLaurent.eval (L := F₁) (x ^ 2) (w.F_laurent j₁) *
              (EntireLaurent.eval (L := F₁) 1 (w.F_laurent k)) ^ 3) =
          (EntireLaurent.eval (L := F₁) x (w.F_laurent j₃)) ^ 4 := by
  intro hq0 hq1 r_N
  let T := RMLevelIndex P e (r * r * n)
  let R_N := Polyannulus F₁ (Module.finrank ℚ F) r_N
  let φ_N : Spec (.of R_N) ⟶ X.A_U.left := (w.u_symm N hN).left ≫ famProj arc eA
  let c_k : F₁ := EntireLaurent.eval (L := F₁) 1 (w.F_laurent k)
  let L₀ := (levelCoordBundle C 0).pull X.U_ab.ι
  have htk : New.LandsIn (arcBaseMapF₁ arc E' F₁) (L₀.opens k) :=
    landsIn_levelCoordBundle_of_eval_one_ne_zero arc eA w hk
  have hφ_hom : φ_N ≫ X.A_U.hom = Spec.algebraMap F₁ R_N ≫ arcBaseMapF₁ arc E' F₁ := by
    rw [Category.assoc, famProj_comp_hom, ← Category.assoc, (w.u_symm N hN).w]; rfl
  have hφ_lands_L0 : New.LandsIn (φ_N ≫ X.A_U.hom) (L₀.opens k) := by
    rw [hφ_hom]; exact htk.comp _
  let sF (j : T) : Γ(Spec (.of R_N), ⊤) := (Scheme.ΓSpecIso (.of R_N)).inv ((w.F_laurent j).toPolyannulus r_N)
  let sP (j : T) : Γ(Spec (.of R_N), ⊤) :=
    (Scheme.ΓSpecIso (.of R_N)).inv ((powTwoLaurent (w.F_laurent j)).toPolyannulus r_N)
  let sC : Γ(Spec (.of R_N), ⊤) := (Scheme.ΓSpecIso (.of R_N)).inv (algebraMap F₁ R_N (c_k ^ 3))
  have hcoords_F (B : CommRingCat) (t : Spec B ⟶ Spec (.of R_N)) :
      X.N_U.IsHomogeneousCoords (t ≫ φ_N) (fun j ↦ New.PointFn.ofSection (sF j) B t) := by
    have h1 := w.hu_symm_coords N hN B (Spec.preimage t).hom
    rw [IsHomogeneousCoords.pull_iff, IsHomogeneousCoords.pull_iff, Category.assoc, Category.assoc] at h1
    have hspec : Spec.map (CommRingCat.ofHom (Spec.preimage t).hom) = t := Spec.map_preimage t
    rw [hspec] at h1
    have hfn : (fun j ↦ New.PointFn.ofSection (sF j) B t) =
        fun j ↦ (Spec.preimage t).hom ((w.F_laurent j).toPolyannulus r_N) := funext fun j ↦ by
      conv_lhs => rw [← hspec, New.PointFn.ofSection_ΓSpecIso_inv]
      rfl
    rw [hfn]; exact h1
  have hcoords_P (B : CommRingCat) (t : Spec B ⟶ Spec (.of R_N)) :
      X.N_U.IsHomogeneousCoords (t ≫ φ_N ≫ ((2 : ℕ) • 𝟙 X.A_U).left)
        (fun j ↦ New.PointFn.ofSection (sP j) B t) := by
    have h1 := w.hu_symm_coords (2 * N) (by omega) B ((Spec.preimage t).hom.comp (symmSqAlgHom hq0 hq1 N).toRingHom)
    rw [IsHomogeneousCoords.pull_iff, IsHomogeneousCoords.pull_iff,
      Category.assoc, Category.assoc, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc] at h1
    have hspec : Spec.map (CommRingCat.ofHom (Spec.preimage t).hom) = t := Spec.map_preimage t
    rw [hspec] at h1
    change X.N_U.IsHomogeneousCoords
      (t ≫ Spec.map (CommRingCat.ofHom (symmSqAlgHom hq0 hq1 N).toRingHom) ≫
        (w.u_symm (2 * N) (by omega)).left ≫ famProj arc eA) _ at h1
    rw [← symm_comp_mul2 arc eA w N hN] at h1
    have hfn : (fun j ↦ New.PointFn.ofSection (sP j) B t) =
        fun j ↦ ((Spec.preimage t).hom.comp (symmSqAlgHom hq0 hq1 N).toRingHom)
          ((w.F_laurent j).toPolyannulus _) := funext fun j ↦ by
      change New.PointFn.ofSection (sP j) B t =
        (Spec.preimage t).hom (symmSqAlgHom hq0 hq1 N ((w.F_laurent j).toPolyannulus _))
      rw [toPolyannulus_powTwoLaurent_eq_symmSq]
      conv_lhs => rw [← hspec, New.PointFn.ofSection_ΓSpecIso_inv]
      rfl
    rw [hfn]; exact h1
  let V : T × T → (Spec (.of R_N)).Opens := fun p ↦ φ_N ⁻¹ᵁ (rmTwoPullBundle X).opens ((p.1, k), p.2)
  have hV_cov : TopologicalSpace.IsOpenCover V := eq_top_iff.mpr fun x _ ↦ by
    have h1 : (φ_N ≫ ((2 : ℕ) • 𝟙 X.A_U).left) x ∈ ⨆ j₁, X.N_U.opens j₁ := X.N_U.cover ▸ trivial
    have h3 : φ_N x ∈ ⨆ j₃, X.N_U.opens j₃ := X.N_U.cover ▸ trivial
    obtain ⟨j₁, hj₁⟩ := TopologicalSpace.Opens.mem_iSup.mp h1
    obtain ⟨j₃, hj₃⟩ := TopologicalSpace.Opens.mem_iSup.mp h3
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨(j₁, j₃), ⟨⟨hj₁, hφ_lands_L0 (Set.mem_univ x)⟩, hj₃⟩⟩
  let numFn (p : T × T) : New.PointFn (Spec (.of R_N)) := New.PointFn.ofSection (sF p.2) ^ 4
  let denFn (p : T × T) : New.PointFn (Spec (.of R_N)) :=
    (rmRigidTwoFrame X ((p.1, k), p.2)).pull φ_N * New.PointFn.ofSection (sP p.1) * New.PointFn.ofSection sC
  have hnum_reg (p : T × T) : (numFn p).IsRegularOn (V p) := fun _ _ φ t _ ↦ by
    simp only [numFn, Pi.pow_apply, map_pow]; rw [New.PointFn.isRegularOn_ofSection (sF p.2) φ t New.landsIn_top]
  have hden_reg (p : T × T) : (denFn p).IsRegularOn (V p) := by
    have h1 : ((rmRigidTwoFrame X ((p.1, k), p.2)).pull φ_N).IsRegularOn (V p) :=
      ((rmRigidTwoFrame_isFrame X).1.1 ((p.1, k), p.2)).pull φ_N
    have h2 : (New.PointFn.ofSection (sP p.1)).IsRegularOn (V p) :=
      (New.PointFn.isRegularOn_ofSection (sP p.1)).mono le_top
    have h3 : (New.PointFn.ofSection sC).IsRegularOn (V p) :=
      (New.PointFn.isRegularOn_ofSection sC).mono le_top
    exact ((h1.mul h2).mul h3).mono (by simp)
  have hV_parts (p : T × T) {B : CommRingCat} {t : Spec B ⟶ Spec (.of R_N)} (ht : New.LandsIn t (V p)) :
      New.LandsIn (t ≫ φ_N) ((rmTwoPullBundle X).opens ((p.1, k), p.2)) ∧
      New.LandsIn (t ≫ φ_N ≫ ((2 : ℕ) • 𝟙 X.A_U).left) (X.N_U.opens p.1) ∧
      New.LandsIn (t ≫ φ_N ≫ X.A_U.hom) (L₀.opens k) ∧
      New.LandsIn (t ≫ φ_N) (X.N_U.opens p.2) := by
    have h0 : New.LandsIn (t ≫ φ_N) ((rmTwoPullBundle X).opens ((p.1, k), p.2)) :=
      New.landsIn_preimage.mp ht
    have h12 : New.LandsIn (t ≫ φ_N) (((2 : ℕ) • 𝟙 X.A_U).left ⁻¹ᵁ X.N_U.opens p.1 ⊓
        X.A_U.hom ⁻¹ᵁ L₀.opens k) ∧ New.LandsIn (t ≫ φ_N) (X.N_U.opens p.2) :=
      New.landsIn_inf.mp h0
    have h1 : New.LandsIn (t ≫ φ_N) (((2 : ℕ) • 𝟙 X.A_U).left ⁻¹ᵁ X.N_U.opens p.1) ∧
        New.LandsIn (t ≫ φ_N) (X.A_U.hom ⁻¹ᵁ L₀.opens k) := New.landsIn_inf.mp h12.1
    exact ⟨h0, by rw [← Category.assoc]; exact New.landsIn_preimage.mp h1.1,
      by rw [← Category.assoc]; exact New.landsIn_preimage.mp h1.2, h12.2⟩
  have hnum_unit (p : T × T) (B : CommRingCat) (t : Spec B ⟶ Spec (.of R_N)) (ht : New.LandsIn t (V p)) :
      IsUnit (numFn p B t) :=
    (((hcoords_F B t).landsIn_iff_isUnit p.2).mp (hV_parts p ht).2.2.2).pow 4
  have hden_unit (p : T × T) (B : CommRingCat) (t : Spec B ⟶ Spec (.of R_N)) (ht : New.LandsIn t (V p)) :
      IsUnit (denFn p B t) := by
    have hparts := hV_parts p ht
    have hu1 : IsUnit (rmRigidTwoFrame X ((p.1, k), p.2) B (t ≫ φ_N)) :=
      (rmRigidTwoFrame_isFrame X).2 ((p.1, k), p.2) B (t ≫ φ_N) hparts.1
    have hu2 : IsUnit (New.PointFn.ofSection (sP p.1) B t) :=
      ((hcoords_P B t).landsIn_iff_isUnit p.1).mp hparts.2.1
    have hu3 : IsUnit (New.PointFn.ofSection sC B t) := by
      rw [← Spec.map_preimage t, New.PointFn.ofSection_ΓSpecIso_inv]
      exact ((pow_ne_zero 3 hk).isUnit.map (algebraMap F₁ R_N)).map (Spec.preimage t).hom
    exact (hu1.mul hu2).mul hu3
  have hcross_eq (a b : T × T) (B : CommRingCat) (t : Spec B ⟶ Spec (.of R_N))
      (ha : New.LandsIn t (V a)) (hb : New.LandsIn t (V b)) :
      numFn a B t * denFn b B t = numFn b B t * denFn a B t := by
    have haP := hV_parts a ha; have hbP := hV_parts b hb
    have htr := (rmRigidTwoFrame_isFrame X).1.2 ((a.1, k), a.2) ((b.1, k), b.2) B (t ≫ φ_N) haP.1 hbP.1
    have hkk : L₀.transition k k B ((t ≫ φ_N) ≫ X.A_U.hom) = 1 :=
      L₀.transition_self k B _ (by rw [Category.assoc]; exact haP.2.2.1)
    have htrP : X.N_U.transition a.1 b.1 B ((t ≫ φ_N) ≫ ((2 : ℕ) • 𝟙 X.A_U).left) *
        New.PointFn.ofSection (sP a.1) B t = New.PointFn.ofSection (sP b.1) B t := by
      rw [Category.assoc, (hcoords_P B t).transition_eq_mul_inverse (((hcoords_P B t).landsIn_iff_isUnit a.1).mp haP.2.1) b.1,
        mul_assoc, Ring.inverse_mul_cancel _ (((hcoords_P B t).landsIn_iff_isUnit a.1).mp haP.2.1), mul_one]
    have htrF : X.N_U.transition b.2 a.2 B (t ≫ φ_N) * New.PointFn.ofSection (sF b.2) B t =
        New.PointFn.ofSection (sF a.2) B t := by
      rw [(hcoords_F B t).transition_eq_mul_inverse (((hcoords_F B t).landsIn_iff_isUnit b.2).mp hbP.2.2.2) a.2,
        mul_assoc, Ring.inverse_mul_cancel _ (((hcoords_F B t).landsIn_iff_isUnit b.2).mp hbP.2.2.2), mul_one]
    have htr_val : (rmTwoPullBundle X).transition ((a.1, k), a.2) ((b.1, k), b.2) B (t ≫ φ_N) =
        X.N_U.transition a.1 b.1 B ((t ≫ φ_N) ≫ ((2 : ℕ) • 𝟙 X.A_U).left) *
          L₀.transition k k B ((t ≫ φ_N) ≫ X.A_U.hom) ^ 3 *
          X.N_U.transition b.2 a.2 B (t ≫ φ_N) ^ 4 := rfl
    rw [htr_val, hkk, one_pow, mul_one] at htr
    change New.PointFn.ofSection (sF a.2) B t ^ 4 *
        (rmRigidTwoFrame X ((b.1, k), b.2) B (t ≫ φ_N) * New.PointFn.ofSection (sP b.1) B t * New.PointFn.ofSection sC B t) =
      New.PointFn.ofSection (sF b.2) B t ^ 4 *
        (rmRigidTwoFrame X ((a.1, k), a.2) B (t ≫ φ_N) * New.PointFn.ofSection (sP a.1) B t * New.PointFn.ofSection sC B t)
    rw [htr, ← htrP, ← htrF]; ring
  obtain ⟨sU, hsU⟩ := New.PointFn.exists_ofSection_glue (𝟙 (Spec (.of R_N))) (U := ⊤) hV_cov
    (fun p B t ↦ numFn p B t * Ring.inverse (denFn p B t))
    (fun p ↦ ((hnum_reg p).mul (isRegularOn_ringInverse (hden_reg p) (hden_unit p))).mono (by simp))
    (fun a b B t s hts _ ha hb ↦ by
      obtain rfl : t = s := by simpa using hts
      have hda := hden_unit a B t ha; have hdb := hden_unit b B t hb
      refine hda.mul_right_inj.mp (hdb.mul_right_inj.mp ?_)
      calc denFn b B t * (denFn a B t * (numFn a B t * Ring.inverse (denFn a B t)))
          = numFn a B t * denFn b B t * (denFn a B t * Ring.inverse (denFn a B t)) := by ring
        _ = numFn b B t * denFn a B t * 1 := by rw [hcross_eq a b B t ha hb, Ring.mul_inverse_cancel _ hda]
        _ = numFn b B t * denFn a B t * (denFn b B t * Ring.inverse (denFn b B t)) := by rw [Ring.mul_inverse_cancel _ hdb]
        _ = denFn b B t * (denFn a B t * (numFn b B t * Ring.inverse (denFn b B t))) := by ring)
  obtain ⟨sV, hsV⟩ := New.PointFn.exists_ofSection_glue (𝟙 (Spec (.of R_N))) (U := ⊤) hV_cov
    (fun p B t ↦ denFn p B t * Ring.inverse (numFn p B t))
    (fun p ↦ ((hden_reg p).mul (isRegularOn_ringInverse (hnum_reg p) (hnum_unit p))).mono (by simp))
    (fun a b B t s hts _ ha hb ↦ by
      obtain rfl : t = s := by simpa using hts
      have hna := hnum_unit a B t ha; have hnb := hnum_unit b B t hb
      refine hna.mul_right_inj.mp (hnb.mul_right_inj.mp ?_)
      calc numFn b B t * (numFn a B t * (denFn a B t * Ring.inverse (numFn a B t)))
          = numFn b B t * denFn a B t * (numFn a B t * Ring.inverse (numFn a B t)) := by ring
        _ = numFn a B t * denFn b B t * 1 := by rw [← hcross_eq a b B t ha hb, Ring.mul_inverse_cancel _ hna]
        _ = numFn a B t * denFn b B t * (numFn b B t * Ring.inverse (numFn b B t)) := by rw [Ring.mul_inverse_cancel _ hnb]
        _ = numFn b B t * (numFn a B t * (denFn b B t * Ring.inverse (numFn b B t))) := by ring)
  have hUV : New.PointFn.ofSection sU (.of R_N) (𝟙 (Spec (.of R_N))) *
      New.PointFn.ofSection sV (.of R_N) (𝟙 (Spec (.of R_N))) = 1 :=
    (((New.PointFn.isRegularOn_ofSection sU).mul (New.PointFn.isRegularOn_ofSection sV)).mono (by simp)).ext_of_dominant_of_isOpenCover
      (𝟙 _) (show (1 : New.PointFn (Spec (.of R_N))).IsRegularOn ⊤ from fun _ _ _ _ _ ↦ by simp)
      hV_cov (fun p B t _ hp ↦ by
        simp only [Category.comp_id, Pi.mul_apply, Pi.one_apply]
        have hu := hsU p B t New.landsIn_top hp; have hv := hsV p B t New.landsIn_top hp
        rw [Category.comp_id] at hu hv; rw [hu, hv]
        calc numFn p B t * Ring.inverse (denFn p B t) * (denFn p B t * Ring.inverse (numFn p B t))
            = (numFn p B t * Ring.inverse (numFn p B t)) * (Ring.inverse (denFn p B t) * denFn p B t) := by ring
          _ = 1 := by rw [Ring.mul_inverse_cancel _ (hnum_unit p B t hp), Ring.inverse_mul_cancel _ (hden_unit p B t hp), mul_one])
      (.of R_N) (𝟙 _) New.landsIn_top
  let u_val : R_N := (Scheme.ΓSpecIso (.of R_N)).hom sU
  let v_val : R_N := (Scheme.ΓSpecIso (.of R_N)).hom sV
  have huv_eq : u_val * v_val = 1 := by
    have h1 (s : Γ(Spec (.of R_N), ⊤)) : New.PointFn.ofSection s (.of R_N) (𝟙 (Spec (.of R_N))) =
        (Scheme.ΓSpecIso (.of R_N)).hom s := by
      rw [← Spec.map_id, show s = (Scheme.ΓSpecIso (.of R_N)).inv ((Scheme.ΓSpecIso (.of R_N)).hom s)
        from (Iso.hom_inv_id_apply _ _).symm, New.PointFn.ofSection_ΓSpecIso_inv]
      change (Scheme.ΓSpecIso (.of R_N)).hom s =
        (Scheme.ΓSpecIso (.of R_N)).hom ((Scheme.ΓSpecIso (.of R_N)).inv ((Scheme.ΓSpecIso (.of R_N)).hom s))
      rw [Iso.inv_hom_id_apply]
    rwa [h1 sU, h1 sV] at hUV
  refine ⟨⟨u_val, v_val, huv_eq, (mul_comm _ _).trans huv_eq⟩, fun x hx j₁ j₃ hj₁ hj₃ ↦ ?_⟩
  let ev := Polyannulus.eval (K := F₁) (L := F₁) r_N x hx
  let t : Spec (.of F₁) ⟶ Spec (.of R_N) := Spec.map (CommRingCat.ofHom ev.toRingHom)
  have ht_φ : t ≫ φ_N = (w.u_F₁ x).left ≫ famProj arc eA := by
    dsimp only [t, φ_N]; rw [← Category.assoc, w.hu_symm_eval N hN x hx]
  have hev_s (f : R_N) : New.PointFn.ofSection ((Scheme.ΓSpecIso (.of R_N)).inv f) (.of F₁) t = ev f :=
    New.PointFn.ofSection_ΓSpecIso_inv (CommRingCat.ofHom ev.toRingHom) f
  have hev_F (j : T) : New.PointFn.ofSection (sF j) (.of F₁) t = EntireLaurent.eval (L := F₁) x (w.F_laurent j) := by
    rw [hev_s]; rw [Polyannulus.eval_apply, EntireLaurent.eval_apply]; rfl
  have hev_P (j : T) : New.PointFn.ofSection (sP j) (.of F₁) t = EntireLaurent.eval (L := F₁) (x ^ 2) (w.F_laurent j) := by
    rw [hev_s, ← powTwoLaurent_eval x (w.F_laurent j), Polyannulus.eval_apply, EntireLaurent.eval_apply]; rfl
  have hev_C : New.PointFn.ofSection sC (.of F₁) t = c_k ^ 3 := by rw [hev_s]; exact ev.commutes (c_k ^ 3)
  have ht_V : New.LandsIn t (V (j₁, j₃)) := by
    change New.LandsIn t (φ_N ⁻¹ᵁ (rmTwoPullBundle X).opens ((j₁, k), j₃))
    rw [New.landsIn_preimage, rmTwoPullBundle, LineBundle.mul_opens, LineBundle.mul_opens,
      LineBundle.inv_opens, lineBundlePow_opens, LineBundle.pull_opens, LineBundle.pull_opens,
      New.landsIn_inf, New.landsIn_inf, New.landsIn_preimage, New.landsIn_preimage,
      Category.assoc, Category.assoc]
    refine ⟨⟨((hcoords_P (.of F₁) t).landsIn_iff_isUnit j₁).mpr (by rw [hev_P]; exact hj₁.isUnit),
      hφ_lands_L0.comp t⟩, ((hcoords_F (.of F₁) t).landsIn_iff_isUnit j₃).mpr (by rw [hev_F]; exact hj₃.isUnit)⟩
  have hev_U : New.PointFn.ofSection sU (.of F₁) t = ev u_val := by
    rw [show sU = (Scheme.ΓSpecIso (.of R_N)).inv u_val from (Iso.hom_inv_id_apply _ _).symm]; exact hev_s u_val
  have hval := hsU (j₁, j₃) (.of F₁) t New.landsIn_top ht_V
  rw [Category.comp_id, hev_U] at hval
  have hden_eq : denFn (j₁, j₃) (.of F₁) t =
      rmRigidTwoFrame X ((j₁, k), j₃) (.of F₁) ((w.u_F₁ x).left ≫ famProj arc eA) *
        EntireLaurent.eval (L := F₁) (x ^ 2) (w.F_laurent j₁) * c_k ^ 3 := by
    simp only [denFn, Pi.mul_apply, New.PointFn.pull, ht_φ, hev_P, hev_C]
  have hnum_eq : numFn (j₁, j₃) (.of F₁) t = (EntireLaurent.eval (L := F₁) x (w.F_laurent j₃)) ^ 4 := by
    simp only [numFn, Pi.pow_apply, hev_F]
  change ev u_val * (rmRigidTwoFrame X ((j₁, k), j₃) (.of F₁) ((w.u_F₁ x).left ≫ famProj arc eA) *
      EntireLaurent.eval (L := F₁) (x ^ 2) (w.F_laurent j₁) * c_k ^ 3) =
    (EntireLaurent.eval (L := F₁) x (w.F_laurent j₃)) ^ 4
  rw [← hden_eq, hval, mul_assoc, Ring.inverse_mul_cancel _ (hden_unit (j₁, j₃) (.of F₁) t ht_V), mul_one, hnum_eq]

end RigidTwoPoly

end Lib.HilbertModularForms.Geometry.Engine
