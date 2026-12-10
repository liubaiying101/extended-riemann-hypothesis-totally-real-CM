module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.Setup
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.TameGlobQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.TensorQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.PullbackAffineSections
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.Integrality
import Mathlib.RingTheory.Flat.Localization
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Unramified Tame Base `q`-Expansion `qExp_tame_unr` (`TameQExp`)

Constructs the algebraic `KUnr U`-compatible `q`-expansion
`qExp_tame_unr : (Y_tame_unr U c).functionField →+* Frac(FormalQSeries F (M_lev U c) (KUnr U))`
via `pullbackTensorEquivOfIsAffineOpen` and `tensorQExpHom_injective` (without any `O_unr ↪ ℂ`
embedding), together with compatibility along `φK_tame_unr` and `prY_tame_unr`.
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

section TameUnrQExp

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- `prY_tame_unr U c : Y_tame_unr U c ⟶ U.G.Y c` is dominant (flat + integral). -/
theorem isDominant_prY_tame_unr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) : IsDominant (prY_tame_unr U c) := by
  let : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  let : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  have : Flat (prY_tame_unr U c) := flat_prY_tame_unr U c
  obtain ⟨y₀⟩ := (inferInstance : Nonempty (Y_tame_unr U c))
  obtain ⟨z, -, hzf⟩ := Flat.generalizingMap (prY_tame_unr U c)
    (genericPoint_specializes (prY_tame_unr U c y₀))
  have hgen : prY_tame_unr U c (genericPoint (Y_tame_unr U c)) = genericPoint (U.G.Y c) := by
    have hsp : prY_tame_unr U c (genericPoint (Y_tame_unr U c)) ⤳ genericPoint (U.G.Y c) :=
      hzf ▸ (genericPoint_specializes z).map (prY_tame_unr U c).continuous
    refine ((genericPoint_spec (U.G.Y c)).eq ?_).symm
    rw [isGenericPoint_def]
    have hsub : closure {genericPoint (U.G.Y c)} ⊆
        closure {prY_tame_unr U c (genericPoint (Y_tame_unr U c))} :=
      closure_minimal (Set.singleton_subset_iff.mpr (hsp.mem_closed isClosed_closure (subset_closure rfl)))
        isClosed_closure
    rw [(genericPoint_spec (U.G.Y c)), Set.univ_subset_iff] at hsub
    exact hsub
  refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_subset
    (closure_mono (Set.singleton_subset_iff.mpr ⟨genericPoint (Y_tame_unr U c), hgen⟩))
    (genericPoint_spec (U.G.Y c)))⟩

/-- Structure ring map `U.S.OUnr →+* (Y_tame_unr U c).functionField`. -/
def φO_tame_unr (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    U.S.OUnr →+* (Y_tame_unr U c).functionField :=
  letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  toStalkO (sY_tame_unr U c) (genericPoint (Y_tame_unr U c))

noncomputable def tameAffineChart (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
    { W : (U.G.Y c).Opens // IsAffineOpen W ∧ genericPoint (U.G.Y c) ∈ W } :=
  letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  let h := exists_isAffineOpen_mem_and_subset (U := (⊤ : (U.G.Y c).Opens)) (Set.mem_univ (genericPoint (U.G.Y c)))
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩

lemma toKUnr_algebraMap (U : S7CommonUnramifiedSetup P p m_aux hpm) (o : U.G.OGlob) :
    algebraMap U.S.OUnr (KUnr U) (U.S.toUnr o) = toKUnr U (algebraMap U.G.OGlob U.G.KGlob o) := by
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  dsimp only [toKUnr]
  exact (IsFractionRing.lift_algebraMap (A := U.G.OGlob) (K := U.G.KGlob)
    (g := (algebraMap U.S.OUnr (KUnr U)).comp U.S.toUnr)
    (fun a b hab ↦ U.S.toUnr_injective (IsFractionRing.injective U.S.OUnr (KUnr U) hab)) o).symm

lemma germ_toOpenO_φK (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F)
    (W : (M.Y c).Opens)
    (hxW : letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c;
      genericPoint (M.Y c) ∈ W) (o : M.OGlob) :
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : Nonempty W := ⟨⟨genericPoint (M.Y c), hxW⟩⟩
    ((M.Y c).germToFunctionField W).hom (toOpenO (M.sY c) W o) =
      φK_Y_glob M c (algebraMap M.OGlob M.KGlob o) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let : Nonempty W := ⟨⟨genericPoint (M.Y c), hxW⟩⟩
  rw [germ_toOpenO_eq_toStalkO (M.sY c) W hxW o]
  dsimp only [φK_Y_glob]
  exact (IsFractionRing.lift_algebraMap (A := M.OGlob) (K := M.KGlob) (g := φO_Y_glob M c) _ o).symm

def chartUnrHom (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (W : (U.G.Y c).Opens) (hW : IsAffineOpen W)
    (hxW : letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c;
      genericPoint (U.G.Y c) ∈ W) :
    let M_lev := rmLevelLiftQLattice (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c)
    letI : IsDomain (FormalQSeries F M_lev (KUnr U)) := isDomain_formalQSeries
    Γ(Y_tame_unr U c, prY_tame_unr U c ⁻¹ᵁ W) →+* FractionRing (FormalQSeries F M_lev (KUnr U)) :=
  letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  letI : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  letI := openAlgebraO (U.G.sY c) W
  letI := bcOpenAlgebraO (U.G.sY c) U.S.OUnr (prY_tame_unr U c ⁻¹ᵁ W)
  letI : Nonempty W := ⟨⟨genericPoint (U.G.Y c), hxW⟩⟩
  unrChartQExpHom (toKUnr U) (φK_Y_glob U.G c) (M_lev U c) (qExp_Y_glob U.G c)
    (qExp_Y_glob_φK U.G c)
    (pullbackTensorEquivOfIsAffineOpen (U.G.sY c) (R' := U.S.OUnr) hW).toRingEquiv
    ((U.G.Y c).germToFunctionField W).hom (germ_toOpenO_φK U.G c W hxW)
    (algebraMap U.S.OUnr (KUnr U)) (toKUnr_algebraMap U)

lemma chartUnrHom_injective (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) (W : (U.G.Y c).Opens) (hW : IsAffineOpen W)
    (hxW : letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c;
      genericPoint (U.G.Y c) ∈ W) :
    Function.Injective (chartUnrHom U c W hW hxW) := by
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  let : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  let := openAlgebraO (U.G.sY c) W
  let := bcOpenAlgebraO (U.G.sY c) U.S.OUnr (prY_tame_unr U c ⁻¹ᵁ W)
  have : Nonempty W := ⟨⟨genericPoint (U.G.Y c), hxW⟩⟩
  have hfrac := functionField_isFractionRing_of_isAffineOpen (U.G.Y c) W hW
  exact unrChartQExpHom_injective (toKUnr U) (φK_Y_glob U.G c) (M_lev U c)
    (qExp_Y_glob U.G c) (qExp_Y_glob_φK U.G c)
    (pullbackTensorEquivOfIsAffineOpen (U.G.sY c) (R' := U.S.OUnr) hW).toRingEquiv
    ((U.G.Y c).germToFunctionField W).hom (germ_toOpenO_φK U.G c W hxW)
    (IsFractionRing.injective Γ(U.G.Y c, W) (U.G.Y c).functionField)
    (algebraMap U.S.OUnr (KUnr U)) (toKUnr_algebraMap U)
    (IsFractionRing.injective U.S.OUnr (KUnr U))
    U.S.flat_toUnr

private lemma chartUnrHom_left (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) (W : (U.G.Y c).Opens) (hW : IsAffineOpen W)
    (hxW : letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c;
      genericPoint (U.G.Y c) ∈ W)
    (s : Γ(U.G.Y c, W)) :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
    letI : Nonempty W := ⟨⟨genericPoint (U.G.Y c), hxW⟩⟩
    letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
    chartUnrHom U c W hW hxW ((prY_tame_unr U c).app W s) =
      mapFracFormalQSeries (M_lev U c) (toKUnr U).injective
        (qExp_Y_glob U.G c (((U.G.Y c).germToFunctionField W).hom s)) := by
  have : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  have : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  let : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  let := openAlgebraO (U.G.sY c) W
  let := bcOpenAlgebraO (U.G.sY c) U.S.OUnr (prY_tame_unr U c ⁻¹ᵁ W)
  let : Nonempty W := ⟨⟨genericPoint (U.G.Y c), hxW⟩⟩
  have hpb := pullbackTensorHom_tmul (U.G.sY c) U.S.OUnr W s (1 : U.S.OUnr)
  rw [map_one, mul_one] at hpb
  have hpb_eq (x) : pullbackTensorHom (U.G.sY c) U.S.OUnr W x =
      (pullbackTensorEquivOfIsAffineOpen (U.G.sY c) (R' := U.S.OUnr) hW).toRingEquiv x := rfl
  rw [hpb_eq] at hpb
  rw [← hpb]
  exact unrChartQExpHom_left (toKUnr U) (φK_Y_glob U.G c) (M_lev U c)
    (qExp_Y_glob U.G c) (qExp_Y_glob_φK U.G c)
    (pullbackTensorEquivOfIsAffineOpen (U.G.sY c) (R' := U.S.OUnr) hW).toRingEquiv
    ((U.G.Y c).germToFunctionField W).hom (germ_toOpenO_φK U.G c W hxW)
    (algebraMap U.S.OUnr (KUnr U)) (toKUnr_algebraMap U) s

private lemma chartUnrHom_right (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) (W : (U.G.Y c).Opens) (hW : IsAffineOpen W)
    (hxW : letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c;
      genericPoint (U.G.Y c) ∈ W)
    (o : U.S.OUnr) :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
    letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
    chartUnrHom U c W hW hxW (toOpenR' (U.G.sY c) U.S.OUnr (prY_tame_unr U c ⁻¹ᵁ W) o) =
      algebraMap (FormalQSeries F (M_lev U c) (KUnr U)) _
        (FormalQSeries.constHom (algebraMap U.S.OUnr (KUnr U) o)) := by
  have : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  have : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  let : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  let := openAlgebraO (U.G.sY c) W
  let := bcOpenAlgebraO (U.G.sY c) U.S.OUnr (prY_tame_unr U c ⁻¹ᵁ W)
  let : Nonempty W := ⟨⟨genericPoint (U.G.Y c), hxW⟩⟩
  have hpb := pullbackTensorHom_tmul (U.G.sY c) U.S.OUnr W (1 : Γ(U.G.Y c, W)) o
  rw [map_one, one_mul] at hpb
  have hpb_eq (x) : pullbackTensorHom (U.G.sY c) U.S.OUnr W x =
      (pullbackTensorEquivOfIsAffineOpen (U.G.sY c) (R' := U.S.OUnr) hW).toRingEquiv x := rfl
  rw [hpb_eq] at hpb
  rw [← hpb]
  exact unrChartQExpHom_right (toKUnr U) (φK_Y_glob U.G c) (M_lev U c)
    (qExp_Y_glob U.G c) (qExp_Y_glob_φK U.G c)
    (pullbackTensorEquivOfIsAffineOpen (U.G.sY c) (R' := U.S.OUnr) hW).toRingEquiv
    ((U.G.Y c).germToFunctionField W).hom (germ_toOpenO_φK U.G c W hxW)
    (algebraMap U.S.OUnr (KUnr U)) (toKUnr_algebraMap U) o

theorem tameUnrChart_isAffine_and_nonempty (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
    let W := (tameAffineChart U c).1
    IsAffineOpen (prY_tame_unr U c ⁻¹ᵁ W) ∧
      genericPoint (Y_tame_unr U c) ∈ prY_tame_unr U c ⁻¹ᵁ W := by
  let : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  let : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  let : IsDominant (prY_tame_unr U c) := isDominant_prY_tame_unr U c
  have : IsAffineHom (prY_tame_unr U c) := by
    let : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
    exact isAffineHom_bcFst (U.G.sY c) (R' := U.S.OUnr)
  refine ⟨(tameAffineChart U c).2.1.preimage (prY_tame_unr U c), ?_⟩
  change prY_tame_unr U c (genericPoint (Y_tame_unr U c)) ∈ (tameAffineChart U c).1
  rw [genericPoint_map_of_isDominant (prY_tame_unr U c)]
  exact (tameAffineChart U c).2.2

/-- Algebraic `KUnr U`-compatible `q`-expansion
`(Y_tame_unr U c).functionField →+* Frac(FormalQSeries F (M_lev U c) (KUnr U))`. -/
def qExp_tame_unr (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
    (Y_tame_unr U c).functionField →+* FractionRing (FormalQSeries F (M_lev U c) (KUnr U)) :=
  letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  let W := (tameAffineChart U c).1
  have hW' := (tameUnrChart_isAffine_and_nonempty U c).1
  have hxW' := (tameUnrChart_isAffine_and_nonempty U c).2
  letI : Nonempty (prY_tame_unr U c ⁻¹ᵁ W : (Y_tame_unr U c).Opens) := ⟨⟨_, hxW'⟩⟩
  haveI : IsFractionRing Γ(Y_tame_unr U c, prY_tame_unr U c ⁻¹ᵁ W) (Y_tame_unr U c).functionField :=
    functionField_isFractionRing_of_isAffineOpen (Y_tame_unr U c) _ hW'
  IsFractionRing.lift (A := Γ(Y_tame_unr U c, prY_tame_unr U c ⁻¹ᵁ W))
    (g := chartUnrHom U c W (tameAffineChart U c).2.1 (tameAffineChart U c).2.2)
    (chartUnrHom_injective U c W (tameAffineChart U c).2.1 (tameAffineChart U c).2.2)

private lemma qExp_tame_unr_φO (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) (o : U.S.OUnr) :
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
    qExp_tame_unr U c (φO_tame_unr U c o) =
      algebraMap (FormalQSeries F (M_lev U c) (KUnr U)) _
        (FormalQSeries.constHom (algebraMap U.S.OUnr (KUnr U) o)) := by
  let : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  let : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  let : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  let W := (tameAffineChart U c).1
  let hW := (tameAffineChart U c).2.1
  have hW' := (tameUnrChart_isAffine_and_nonempty U c).1
  have hxW' := (tameUnrChart_isAffine_and_nonempty U c).2
  have : Nonempty (prY_tame_unr U c ⁻¹ᵁ W : (Y_tame_unr U c).Opens) := ⟨⟨_, hxW'⟩⟩
  have : IsFractionRing Γ(Y_tame_unr U c, prY_tame_unr U c ⁻¹ᵁ W) (Y_tame_unr U c).functionField :=
    functionField_isFractionRing_of_isAffineOpen (Y_tame_unr U c) _ hW'
  have hgerm : φO_tame_unr U c o = ((Y_tame_unr U c).germToFunctionField (prY_tame_unr U c ⁻¹ᵁ W)).hom
      (toOpenR' (U.G.sY c) U.S.OUnr (prY_tame_unr U c ⁻¹ᵁ W) o) :=
    (germ_toOpenO_eq_toStalkO (sY_tame_unr U c) (prY_tame_unr U c ⁻¹ᵁ W) hxW' o).symm
  rw [hgerm]
  change qExp_tame_unr U c (algebraMap Γ(Y_tame_unr U c, prY_tame_unr U c ⁻¹ᵁ W)
      (Y_tame_unr U c).functionField (toOpenR' (U.G.sY c) U.S.OUnr (prY_tame_unr U c ⁻¹ᵁ W) o)) = _
  dsimp only [qExp_tame_unr]
  rw [IsFractionRing.lift_algebraMap (A := Γ(Y_tame_unr U c, prY_tame_unr U c ⁻¹ᵁ W))]
  exact chartUnrHom_right U c W (tameAffineChart U c).2.1 (tameAffineChart U c).2.2 o

lemma φO_tame_unr_injective (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    Function.Injective (φO_tame_unr U c) := fun a b hab ↦ by
  let : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  have h1 := congrArg (qExp_tame_unr U c) hab
  rw [qExp_tame_unr_φO U c a, qExp_tame_unr_φO U c b] at h1
  let : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  have h2 := IsFractionRing.injective (FormalQSeries F (M_lev U c) (KUnr U)) _ h1
  have h3 : algebraMap U.S.OUnr (KUnr U) a = algebraMap U.S.OUnr (KUnr U) b := by
    have hc := congrArg (fun f : FormalQSeries F (M_lev U c) (KUnr U) ↦ f.coeff (PosSupport.zero (M_lev U c))) h2
    classical
    change (if PosSupport.zero (M_lev U c) = PosSupport.zero (M_lev U c) then algebraMap U.S.OUnr (KUnr U) a else 0) =
      (if PosSupport.zero (M_lev U c) = PosSupport.zero (M_lev U c) then algebraMap U.S.OUnr (KUnr U) b else 0) at hc
    simpa using hc
  exact IsFractionRing.injective U.S.OUnr (KUnr U) h3

/-- Fraction-field structure map `KUnr U →+* (Y_tame_unr U c).functionField`. -/
def φK_tame_unr (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    KUnr U →+* (Y_tame_unr U c).functionField :=
  letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  IsFractionRing.lift (g := φO_tame_unr U c) (φO_tame_unr_injective U c)

theorem qExp_tame_unr_φK (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (k : KUnr U) :
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
    qExp_tame_unr U c (φK_tame_unr U c k) =
      algebraMap (FormalQSeries F (M_lev U c) (KUnr U)) _ (FormalQSeries.constHom k) := by
  let : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  let : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  let φ_Q : KUnr U →+* FractionRing (FormalQSeries F (M_lev U c) (KUnr U)) :=
    (algebraMap (FormalQSeries F (M_lev U c) (KUnr U)) _).comp FormalQSeries.constHom
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := U.S.OUnr) k
  rw [map_div₀, map_div₀]
  dsimp only [φK_tame_unr]
  rw [IsFractionRing.lift_algebraMap (A := U.S.OUnr),
    IsFractionRing.lift_algebraMap (A := U.S.OUnr),
    qExp_tame_unr_φO U c a, qExp_tame_unr_φO U c b]
  exact (map_div₀ φ_Q _ _).symm

theorem qExp_tame_unr_prY (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (y : letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c;
      (U.G.Y c).functionField) :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
    letI : IsDominant (prY_tame_unr U c) := isDominant_prY_tame_unr U c
    letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
    qExp_tame_unr U c ((dominantFunctionFieldMap (prY_tame_unr U c)).hom y) =
      mapFracFormalQSeries (M_lev U c) (toKUnr U).injective (qExp_Y_glob U.G c y) := by
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  let : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  let : IsDominant (prY_tame_unr U c) := isDominant_prY_tame_unr U c
  let : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  let W := (tameAffineChart U c).1
  let hW := (tameAffineChart U c).2.1
  let hxW := (tameAffineChart U c).2.2
  have : Nonempty W := ⟨⟨_, hxW⟩⟩
  have : IsFractionRing Γ(U.G.Y c, W) (U.G.Y c).functionField :=
    functionField_isFractionRing_of_isAffineOpen (U.G.Y c) W hW
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Γ(U.G.Y c, W)) y
  have h_pt (s : Γ(U.G.Y c, W)) :
      qExp_tame_unr U c ((dominantFunctionFieldMap (prY_tame_unr U c)).hom
          (algebraMap Γ(U.G.Y c, W) (U.G.Y c).functionField s)) =
        mapFracFormalQSeries (M_lev U c) (toKUnr U).injective
          (qExp_Y_glob U.G c (algebraMap Γ(U.G.Y c, W) (U.G.Y c).functionField s)) := by
    have hW' := (tameUnrChart_isAffine_and_nonempty U c).1
    have hxW' := (tameUnrChart_isAffine_and_nonempty U c).2
    have : Nonempty (prY_tame_unr U c ⁻¹ᵁ W : (Y_tame_unr U c).Opens) := ⟨⟨_, hxW'⟩⟩
    have : IsFractionRing Γ(Y_tame_unr U c, prY_tame_unr U c ⁻¹ᵁ W) (Y_tame_unr U c).functionField :=
      functionField_isFractionRing_of_isAffineOpen (Y_tame_unr U c) _ hW'
    have hgerm := congrArg (fun f : Γ(U.G.Y c, W) ⟶ (Y_tame_unr U c).functionField ↦ f.hom s)
      (germToFunctionField_comp_dominantFunctionFieldMap (prY_tame_unr U c) W)
    change (dominantFunctionFieldMap (prY_tame_unr U c)).hom
        (algebraMap Γ(U.G.Y c, W) (U.G.Y c).functionField s) =
      ((Y_tame_unr U c).germToFunctionField (prY_tame_unr U c ⁻¹ᵁ W)).hom ((prY_tame_unr U c).app W s) at hgerm
    rw [hgerm]
    change qExp_tame_unr U c (algebraMap Γ(Y_tame_unr U c, prY_tame_unr U c ⁻¹ᵁ W)
        (Y_tame_unr U c).functionField ((prY_tame_unr U c).app W s)) = _
    dsimp only [qExp_tame_unr]
    rw [IsFractionRing.lift_algebraMap (A := Γ(Y_tame_unr U c, prY_tame_unr U c ⁻¹ᵁ W))]
    exact chartUnrHom_left U c W hW hxW s
  rw [map_div₀, map_div₀, map_div₀, map_div₀, h_pt a, h_pt b]

end TameUnrQExp

end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
