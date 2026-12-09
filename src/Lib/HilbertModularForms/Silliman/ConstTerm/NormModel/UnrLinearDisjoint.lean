module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.GlobL1Field
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.TameQExp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Linear Disjointness of `K(Y_tame_unr c)` and `L₁_glob(c)` over `K(M.Y c)` (`UnrLinearDisjoint`)

Proves `linearIndependent_ι_unr`: any `K(M.Y c)`-linearly independent family inside
`Frac(FormalQSeries F (M_lev U c) U.G.KGlob)` remains `K(Y_tame_unr U c)`-linearly independent
after pushing forward coefficients along `toKUnr U : U.G.KGlob →+* KUnr U`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section UnrLinearDisjoint

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Base-change `q`-series embedding `Frac(FormalQSeries F M_lev U.G.KGlob) →+* Frac(FormalQSeries F M_lev (KUnr U))`. -/
def ι_unr (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
    FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob) →+*
      FractionRing (FormalQSeries F (M_lev U c) (KUnr U)) :=
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  mapFracFormalQSeries (M_lev U c) (toKUnr U).injective

/-- `K(Y_tame_unr U c)`-algebra structure on `Frac(FormalQSeries F (M_lev U c) (KUnr U))`. -/
@[instance_reducible]
def tameUnrAlgFQUnr (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
    Algebra (Y_tame_unr U c).functionField (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
  let : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  let : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  (qExp_tame_unr U c).toAlgebra

/-- `U.G.KGlob`-algebra structure on `KUnr U` via `toKUnr U`. -/
@[instance_reducible]
def kGlobAlgKUnr (U : S7CommonUnramifiedSetup P p m_aux hpm) :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    Algebra U.G.KGlob (KUnr U) :=
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  (toKUnr U).toAlgebra

private lemma coeff_constHom_mul {R : Type*} [CommRing R] (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (r : R) (f : FormalQSeries F M R) (ν : PosSupport M) :
    (FormalQSeries.constHom r * f).coeff ν = r * f.coeff ν := by
  classical
  change ∑ p ∈ posPairs M ν,
      (if p.1 = PosSupport.zero M then r else 0) * f.coeff p.2 = r * f.coeff ν
  rw [Finset.sum_eq_single (PosSupport.zero M, ν) (fun ⟨a, b⟩ hab hne ↦ by
    by_cases ha : a = PosSupport.zero M
    · exact absurd (Prod.ext ha (Subtype.ext
        (by simpa [ha, PosSupport.zero] using FormalQSeries.mem_posPairs.mp hab))) hne
    · simp [ha]) fun h ↦ absurd (FormalQSeries.mem_posPairs.mpr (zero_add ν.1)) h]
  simp

private lemma coeff_sum {R : Type*} [CommRing R] (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {ι : Type*} (s : Finset ι) (f : ι → FormalQSeries F M R) (ν : PosSupport M) :
    (∑ i ∈ s, f i).coeff ν = ∑ i ∈ s, (f i).coeff ν := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih

private lemma qExp_tame_unr_section_finite_sum
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (g : Γ(Y_tame_unr U c, prY_tame_unr U c ⁻¹ᵁ (tameAffineChart U c).1)) :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
    letI : Nonempty (prY_tame_unr U c ⁻¹ᵁ (tameAffineChart U c).1 : (Y_tame_unr U c).Opens) :=
      ⟨⟨_, (tameUnrChart_isAffine_and_nonempty U c).2⟩⟩
    ∃ (m : ℕ) (cg : Fin m → KUnr U) (yg : Fin m → (U.G.Y c).functionField),
      qExp_tame_unr U c
          (((Y_tame_unr U c).germToFunctionField (prY_tame_unr U c ⁻¹ᵁ (tameAffineChart U c).1)).hom g) =
        ∑ j : Fin m, algebraMap (FormalQSeries F (M_lev U c) (KUnr U)) _
            (FormalQSeries.constHom (cg j)) *
          ι_unr U c (qExp_Y_glob U.G c (yg j)) := by
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  let : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  let : IsDominant (prY_tame_unr U c) := isDominant_prY_tame_unr U c
  let : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  let : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  let : Module U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra.toModule
  let : Nonempty ((tameAffineChart U c).1 : (U.G.Y c).Opens) := ⟨⟨_, (tameAffineChart U c).2.2⟩⟩
  let : Nonempty (prY_tame_unr U c ⁻¹ᵁ (tameAffineChart U c).1 : (Y_tame_unr U c).Opens) :=
    ⟨⟨_, (tameUnrChart_isAffine_and_nonempty U c).2⟩⟩
  let := openAlgebraO (U.G.sY c) (tameAffineChart U c).1
  let := bcOpenAlgebraO (U.G.sY c) U.S.OUnr (prY_tame_unr U c ⁻¹ᵁ (tameAffineChart U c).1)
  let e_pb := pullbackTensorEquivOfIsAffineOpen (U.G.sY c) (R' := U.S.OUnr) (tameAffineChart U c).2.1
  obtain ⟨t, rfl⟩ := e_pb.surjective g
  induction t using TensorProduct.inductionOn with
  | tmul s o =>
    have hpb := pullbackTensorHom_tmul (U.G.sY c) U.S.OUnr (tameAffineChart U c).1 s o
    have hpb_eq : pullbackTensorHom (U.G.sY c) U.S.OUnr (tameAffineChart U c).1
          (s ⊗ₜ[U.G.OGlob] o) = e_pb (s ⊗ₜ[U.G.OGlob] o) := rfl
    have hm1 : ((Y_tame_unr U c).germToFunctionField (prY_tame_unr U c ⁻¹ᵁ (tameAffineChart U c).1)).hom
          ((prY_tame_unr U c).app (tameAffineChart U c).1 s *
            toOpenR' (U.G.sY c) U.S.OUnr (prY_tame_unr U c ⁻¹ᵁ (tameAffineChart U c).1) o) =
        ((Y_tame_unr U c).germToFunctionField (prY_tame_unr U c ⁻¹ᵁ (tameAffineChart U c).1)).hom
            ((prY_tame_unr U c).app (tameAffineChart U c).1 s) *
          ((Y_tame_unr U c).germToFunctionField (prY_tame_unr U c ⁻¹ᵁ (tameAffineChart U c).1)).hom
            (toOpenR' (U.G.sY c) U.S.OUnr (prY_tame_unr U c ⁻¹ᵁ (tameAffineChart U c).1) o) :=
      map_mul _ _ _
    rw [← hpb_eq, hpb, hm1, (qExp_tame_unr U c).map_mul]
    have hleft : qExp_tame_unr U c (((Y_tame_unr U c).germToFunctionField
            (prY_tame_unr U c ⁻¹ᵁ (tameAffineChart U c).1)).hom
          ((prY_tame_unr U c).app (tameAffineChart U c).1 s)) =
        ι_unr U c (qExp_Y_glob U.G c (((U.G.Y c).germToFunctionField (tameAffineChart U c).1).hom s)) := by
      have hg := ConcreteCategory.congr_hom
        (germToFunctionField_comp_dominantFunctionFieldMap (prY_tame_unr U c) (tameAffineChart U c).1) s
      simp only [ConcreteCategory.comp_apply] at hg
      rw [← hg]
      exact qExp_tame_unr_prY U c (((U.G.Y c).germToFunctionField (tameAffineChart U c).1).hom s)
    have hright : qExp_tame_unr U c (((Y_tame_unr U c).germToFunctionField
            (prY_tame_unr U c ⁻¹ᵁ (tameAffineChart U c).1)).hom
          (toOpenR' (U.G.sY c) U.S.OUnr (prY_tame_unr U c ⁻¹ᵁ (tameAffineChart U c).1) o)) =
        algebraMap (FormalQSeries F (M_lev U c) (KUnr U)) _
          (FormalQSeries.constHom (algebraMap U.S.OUnr (KUnr U) o)) := by
      have hxW' := (tameUnrChart_isAffine_and_nonempty U c).2
      have hgerm : φO_tame_unr U c o = ((Y_tame_unr U c).germToFunctionField
            (prY_tame_unr U c ⁻¹ᵁ (tameAffineChart U c).1)).hom
          (toOpenR' (U.G.sY c) U.S.OUnr (prY_tame_unr U c ⁻¹ᵁ (tameAffineChart U c).1) o) :=
        (germ_toOpenO_eq_toStalkO (sY_tame_unr U c) (prY_tame_unr U c ⁻¹ᵁ (tameAffineChart U c).1) hxW' o).symm
      rw [← hgerm]
      have hsub : φO_tame_unr U c o = φK_tame_unr U c (algebraMap U.S.OUnr (KUnr U) o) := by
        dsimp only [φK_tame_unr]
        exact (IsFractionRing.lift_algebraMap (A := U.S.OUnr) (φO_tame_unr_injective U c) o).symm
      rw [hsub, qExp_tame_unr_φK U c _]
    rw [hleft, hright]
    refine ⟨1, fun _ ↦ algebraMap U.S.OUnr (KUnr U) o,
      fun _ ↦ ((U.G.Y c).germToFunctionField (tameAffineChart U c).1).hom s, ?_⟩
    rw [Finset.univ_unique, Finset.sum_singleton, mul_comm]
  | add t₁ t₂ ih₁ ih₂ =>
    obtain ⟨m₁, c₁, y₁, h₁⟩ := ih₁
    obtain ⟨m₂, c₂, y₂, h₂⟩ := ih₂
    have ha1 : ((Y_tame_unr U c).germToFunctionField (prY_tame_unr U c ⁻¹ᵁ (tameAffineChart U c).1)).hom
          (e_pb (t₁ + t₂)) =
        ((Y_tame_unr U c).germToFunctionField (prY_tame_unr U c ⁻¹ᵁ (tameAffineChart U c).1)).hom (e_pb t₁) +
          ((Y_tame_unr U c).germToFunctionField (prY_tame_unr U c ⁻¹ᵁ (tameAffineChart U c).1)).hom (e_pb t₂) := by
      rw [map_add, map_add]
    rw [ha1, (qExp_tame_unr U c).map_add, h₁, h₂]
    refine ⟨m₁ + m₂, Fin.addCases c₁ c₂, Fin.addCases y₁ y₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by
      simp only [Fin.addCases_left, Fin.addCases_right]

/-- Linear independence over `K(M.Y c)` in `Frac(FormalQSeries F (M_lev U c) U.G.KGlob)`
transfers to linear independence over `K(Y_tame_unr U c)` along `ι_unr U c`. -/
theorem linearIndependent_ι_unr
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    {ι : Type*} [Fintype ι]
    (v : letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
      ι → FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob))
    (hv : letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
      letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
      letI : Algebra (U.G.Y c).functionField
          (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
        (qExp_Y_glob U.G c).toAlgebra
      LinearIndependent (U.G.Y c).functionField v) :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
    letI : Algebra (Y_tame_unr U c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
      tameUnrAlgFQUnr U c
    LinearIndependent (Y_tame_unr U c).functionField (fun i ↦ ι_unr U c (v i)) := by
  classical
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  let : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  let : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  let : Algebra (U.G.Y c).functionField
      (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
    (qExp_Y_glob U.G c).toAlgebra
  let : Algebra (Y_tame_unr U c).functionField
      (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
    tameUnrAlgFQUnr U c
  let : Algebra U.G.KGlob (KUnr U) := kGlobAlgKUnr U
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro f hsum
  let W := (tameAffineChart U c).1
  let W' := prY_tame_unr U c ⁻¹ᵁ W
  have hW' := (tameUnrChart_isAffine_and_nonempty U c).1
  have hxW' := (tameUnrChart_isAffine_and_nonempty U c).2
  have : Nonempty W' := ⟨⟨_, hxW'⟩⟩
  have : IsFractionRing Γ(Y_tame_unr U c, W') (Y_tame_unr U c).functionField :=
    functionField_isFractionRing_of_isAffineOpen (Y_tame_unr U c) W' hW'
  let rep := fun i ↦ IsFractionRing.div_surjective (A := Γ(Y_tame_unr U c, W')) (f i)
  let d : ι → Γ(Y_tame_unr U c, W') := fun i ↦ (rep i).choose_spec.choose
  let n : ι → Γ(Y_tame_unr U c, W') := fun i ↦ (rep i).choose
  have hd_mem : ∀ i, d i ∈ nonZeroDivisors ↑Γ(Y_tame_unr U c, W') := fun i ↦
    (rep i).choose_spec.choose_spec.1
  have hrep : ∀ i, algebraMap Γ(Y_tame_unr U c, W') (Y_tame_unr U c).functionField (n i) /
      algebraMap Γ(Y_tame_unr U c, W') (Y_tame_unr U c).functionField (d i) = f i := fun i ↦
    (rep i).choose_spec.choose_spec.2
  let D_f : Γ(Y_tame_unr U c, W') := ∏ i, d i
  have hD_f_mem : D_f ∈ nonZeroDivisors ↑Γ(Y_tame_unr U c, W') :=
    Submonoid.prod_mem _ fun i _ ↦ hd_mem i
  have hD_f_ne0 : algebraMap Γ(Y_tame_unr U c, W') (Y_tame_unr U c).functionField D_f ≠ 0 :=
    fun h0 ↦ nonZeroDivisors.ne_zero hD_f_mem
      (IsFractionRing.injective Γ(Y_tame_unr U c, W') (Y_tame_unr U c).functionField
        (h0.trans (map_zero _).symm))
  let g : ι → Γ(Y_tame_unr U c, W') := fun i ↦ n i * ∏ j ∈ Finset.univ.erase i, d j
  have hfg : ∀ i, algebraMap Γ(Y_tame_unr U c, W') (Y_tame_unr U c).functionField (g i) =
      algebraMap Γ(Y_tame_unr U c, W') (Y_tame_unr U c).functionField D_f * f i := fun i ↦ by
    have hd_ne0 : algebraMap Γ(Y_tame_unr U c, W') (Y_tame_unr U c).functionField (d i) ≠ 0 :=
      fun h0 ↦ nonZeroDivisors.ne_zero (hd_mem i)
        (IsFractionRing.injective Γ(Y_tame_unr U c, W') (Y_tame_unr U c).functionField
          (h0.trans (map_zero _).symm))
    have hprod : D_f = d i * ∏ j ∈ Finset.univ.erase i, d j :=
      (Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)).symm
    dsimp only [g]
    rw [← hrep i, hprod, map_mul, map_mul]
    field_simp [hd_ne0]
  have hsum_g : ∑ i, qExp_tame_unr U c
      (algebraMap Γ(Y_tame_unr U c, W') (Y_tame_unr U c).functionField (g i)) * ι_unr U c (v i) = 0 := by
    have hmul : qExp_tame_unr U c (algebraMap Γ(Y_tame_unr U c, W') (Y_tame_unr U c).functionField D_f) *
        (∑ i, f i • ι_unr U c (v i)) = 0 := by rw [hsum, mul_zero]
    rw [Finset.mul_sum] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change qExp_tame_unr U c (algebraMap Γ(Y_tame_unr U c, W') (Y_tame_unr U c).functionField (g i)) *
        ι_unr U c (v i) =
      qExp_tame_unr U c (algebraMap Γ(Y_tame_unr U c, W') (Y_tame_unr U c).functionField D_f) *
        (qExp_tame_unr U c (f i) * ι_unr U c (v i))
    rw [hfg i, (qExp_tame_unr U c).map_mul, mul_assoc]
  let ex := fun i ↦ qExp_tame_unr_section_finite_sum U c (g i)
  let bK := Module.Basis.ofVectorSpace U.G.KGlob (KUnr U)
  let A : Finset _ := Finset.univ.biUnion fun i ↦
    Finset.univ.biUnion fun j : Fin (ex i).choose ↦ (bK.repr ((ex i).choose_spec.choose j)).support
  let u (i : ι) (α : _) : (U.G.Y c).functionField :=
    ∑ j : Fin (ex i).choose, φK_Y_glob U.G c (bK.repr ((ex i).choose_spec.choose j) α) *
      (ex i).choose_spec.choose_spec.choose j
  let w (α : _) : FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob) :=
    ∑ i, qExp_Y_glob U.G c (u i α) * v i
  let cFQ (k : KUnr U) : FractionRing (FormalQSeries F (M_lev U c) (KUnr U)) :=
    algebraMap (FormalQSeries F (M_lev U c) (KUnr U)) _ (FormalQSeries.constHom k)
  have hg_exp : ∀ i, qExp_tame_unr U c
      (algebraMap Γ(Y_tame_unr U c, W') (Y_tame_unr U c).functionField (g i)) =
      ∑ α ∈ A, cFQ (bK α) * ι_unr U c (qExp_Y_glob U.G c (u i α)) := fun i ↦ by
    have hraw := (ex i).choose_spec.choose_spec.choose_spec
    have hcoeff (j : Fin (ex i).choose) :
        cFQ ((ex i).choose_spec.choose j) =
          ∑ α ∈ A, cFQ (bK α) * ι_unr U c (qExp_Y_glob U.G c
            (φK_Y_glob U.G c (bK.repr ((ex i).choose_spec.choose j) α))) := by
      have hsup : (bK.repr ((ex i).choose_spec.choose j)).support ⊆ A :=
        (Finset.subset_biUnion_of_mem
            (fun j : Fin (ex i).choose ↦ (bK.repr ((ex i).choose_spec.choose j)).support)
            (Finset.mem_univ j)).trans
          (Finset.subset_biUnion_of_mem
            (fun i ↦ Finset.univ.biUnion fun j : Fin (ex i).choose ↦
              (bK.repr ((ex i).choose_spec.choose j)).support)
            (Finset.mem_univ i))
      have hb : (ex i).choose_spec.choose j =
          ∑ α ∈ A, (bK.repr ((ex i).choose_spec.choose j) α) • bK α := by
        have hlin : ∑ α ∈ (bK.repr ((ex i).choose_spec.choose j)).support,
            (bK.repr ((ex i).choose_spec.choose j) α) • bK α = (ex i).choose_spec.choose j := by
          have h1 := bK.linearCombination_repr ((ex i).choose_spec.choose j)
          rw [Finsupp.linearCombination_apply] at h1
          exact h1
        exact hlin.symm.trans (Finset.sum_subset hsup fun x _ hx ↦ by
          rw [Finsupp.notMem_support_iff.mp hx, zero_smul])
      conv_lhs => rw [hb]
      change ((algebraMap (FormalQSeries F (M_lev U c) (KUnr U)) _).comp FormalQSeries.constHom)
          (∑ α ∈ A, (bK.repr ((ex i).choose_spec.choose j) α) • bK α) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      change cFQ (toKUnr U (bK.repr _ α) * bK α) = _
      rw [qExp_Y_glob_φK U.G c]
      dsimp only [cFQ, ι_unr]
      rw [mapFracFormalQSeries_algebraMap, map_mul, map_mul, mul_comm]
      congr 1; exact congrArg (algebraMap _ _) (FormalQSeries.ext (funext fun ν ↦ by
        change (if ν = PosSupport.zero _ then toKUnr U _ else 0) =
          toKUnr U (if ν = PosSupport.zero _ then _ else 0)
        split_ifs <;> simp))
    change qExp_tame_unr U c (((Y_tame_unr U c).germToFunctionField W').hom (g i)) = _
    rw [hraw]
    change (∑ j, cFQ ((ex i).choose_spec.choose j) *
        ι_unr U c (qExp_Y_glob U.G c ((ex i).choose_spec.choose_spec.choose j))) = _
    simp_rw [hcoeff, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp_rw [u, map_sum, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_A : ∑ α ∈ A, cFQ (bK α) * ι_unr U c (w α) = 0 := by
    rw [← hsum_g]
    simp_rw [hg_exp, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp_rw [w, map_sum, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  let repW := fun α ↦ IsFractionRing.div_surjective (A := FormalQSeries F (M_lev U c) U.G.KGlob) (w α)
  let dW := fun α ↦ (repW α).choose_spec.choose
  let nW := fun α ↦ (repW α).choose
  let D_w : FormalQSeries F (M_lev U c) U.G.KGlob := ∏ α ∈ A, dW α
  have hD_w_ne0 : D_w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun α _ ↦
    nonZeroDivisors.ne_zero (repW α).choose_spec.choose_spec.1
  let N_w := fun α ↦ nW α * ∏ β ∈ A.erase α, dW β
  have hNw : ∀ α ∈ A, algebraMap (FormalQSeries F (M_lev U c) U.G.KGlob) _ (N_w α) =
      algebraMap (FormalQSeries F (M_lev U c) U.G.KGlob) _ D_w * w α := fun α hα ↦ by
    have hd_mem := (repW α).choose_spec.choose_spec.1
    have hd_ne0 : algebraMap (FormalQSeries F (M_lev U c) U.G.KGlob)
        (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) (dW α) ≠ 0 :=
      fun h0 ↦ nonZeroDivisors.ne_zero hd_mem (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm))
    have hprod : D_w = dW α * ∏ β ∈ A.erase α, dW β := (Finset.mul_prod_erase A dW hα).symm
    have hrepW : algebraMap (FormalQSeries F (M_lev U c) U.G.KGlob) _ (nW α) /
        algebraMap (FormalQSeries F (M_lev U c) U.G.KGlob) _ (dW α) = w α :=
      (repW α).choose_spec.choose_spec.2
    dsimp only [N_w]
    rw [← hrepW, hprod, map_mul, map_mul]
    field_simp [hd_ne0]
  have hQ_zero : ∑ α ∈ A, FormalQSeries.constHom (bK α) *
      TateCuspData.mapFormalQSeries (toKUnr U) (N_w α) = 0 := by
    refine IsFractionRing.injective (FormalQSeries F (M_lev U c) (KUnr U))
      (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) ?_
    rw [map_zero, map_sum]
    have hmul : ι_unr U c (algebraMap (FormalQSeries F (M_lev U c) U.G.KGlob) _ D_w) *
        (∑ α ∈ A, cFQ (bK α) * ι_unr U c (w α)) = 0 := by rw [hsum_A, mul_zero]
    rw [Finset.mul_sum] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [map_mul]
    have h1 : ι_unr U c (algebraMap (FormalQSeries F (M_lev U c) U.G.KGlob) _ (N_w α)) =
        algebraMap (FormalQSeries F (M_lev U c) (KUnr U)) _
          (TateCuspData.mapFormalQSeries (toKUnr U) (N_w α)) := by
      dsimp only [ι_unr]; exact mapFracFormalQSeries_algebraMap (M := M_lev U c) (toKUnr U).injective _
    rw [← h1, hNw α hα, (ι_unr U c).map_mul]
    dsimp only [cFQ]; ring
  have hw0 : ∀ α ∈ A, w α = 0 := fun α hα ↦ by
    have hN0 : N_w α = 0 := FormalQSeries.ext (funext fun ν ↦ by
      have hc0 := congrArg (fun q : FormalQSeries F (M_lev U c) (KUnr U) ↦ q.coeff ν) hQ_zero
      rw [coeff_sum] at hc0
      change ∑ β ∈ A, (FormalQSeries.constHom (bK β) *
          TateCuspData.mapFormalQSeries (toKUnr U) (N_w β)).coeff ν = 0 at hc0
      have hc0' : ∑ β ∈ A, (N_w β).coeff ν • bK β = 0 := by
        rw [← hc0]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [coeff_constHom_mul]
        change toKUnr U ((N_w β).coeff ν) * bK β = bK β * toKUnr U ((N_w β).coeff ν)
        exact mul_comm _ _
      exact (linearIndependent_iff'.mp bK.linearIndependent A (fun β ↦ (N_w β).coeff ν) hc0') α hα)
    have hmul : algebraMap (FormalQSeries F (M_lev U c) U.G.KGlob)
        (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) D_w * w α = 0 := by
      rw [← hNw α hα, hN0, map_zero]
    have hD_FQ : algebraMap (FormalQSeries F (M_lev U c) U.G.KGlob)
        (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) D_w ≠ 0 :=
      fun h0 ↦ hD_w_ne0 (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm))
    exact (mul_eq_zero.mp hmul).resolve_left hD_FQ
  have hu0 : ∀ α ∈ A, ∀ i, u i α = 0 := fun α hα ↦ hv (fun i ↦ u i α) (hw0 α hα)
  intro i
  have hgi0 : qExp_tame_unr U c
      (algebraMap Γ(Y_tame_unr U c, W') (Y_tame_unr U c).functionField (g i)) = 0 := by
    rw [hg_exp i]
    exact Finset.sum_eq_zero fun α hα ↦ by rw [hu0 α hα i, map_zero, map_zero, mul_zero]
  have hgi_alg : algebraMap Γ(Y_tame_unr U c, W') (Y_tame_unr U c).functionField (g i) = 0 :=
    (qExp_tame_unr U c).injective (hgi0.trans (map_zero _).symm)
  rw [hfg i] at hgi_alg
  exact (mul_eq_zero.mp hgi_alg).resolve_left hD_f_ne0

end UnrLinearDisjoint

end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
