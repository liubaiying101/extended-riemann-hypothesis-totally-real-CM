module

public import Lib.HilbertModularForms.Silliman.HasseOdd.AbelianH1Sheaf
public import Lib.HilbertModularForms.Silliman.HasseOdd.CohomologicalHasseAux
public import Lib.HilbertModularForms.Silliman.HasseOdd.CohomologicalHasseBaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback

/-!
# Global Cohomological Hasse Invariant on `sfU_k`

Constructs for all primes `p` (including `p ∣ d_F`) and arbitrary (even
non-reduced) special fibers `sfU_k pkg`:
1. `frobPullbackH1Of`: Frobenius pullback `(F_{U_k})^* (R¹ π_* 𝒪_{A_k}) ⟶ R¹ π_* 𝒪_{A_k}` via
   `higherDirectImageBaseChangeNonAffine` along `Scheme.frobenius_naturality`.
2. `TopDualHodgeIsoOf` & `TopDualHodgeIso`: Serre duality isomorphism `det(R¹ π_* 𝒪_{A_k})∨ ≅ ω_k`.
3. `cohomologicalHasseSectionOf` / `cohomologicalHasseSection`: global section `H` of
   `ω_k^{⊗ (p - 1)}` on `sfU_k pkg`.
4. `cohomologicalHassePowOf` / `cohomologicalHassePow`: global section `H^{m}` of
   `ω_k^{⊗ (m * (p - 1))}` on `sfU_k pkg`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing
  Limits MonoidalCategory NumberField Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Crystalline
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.RMModuli New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.HasseOdd

section AbstractCohomologicalHasse

/-- Canonical tensor-power isomorphism induced by an isomorphism of underlying invertible
sheaves `e : L₁.obj ≅ L₂.obj`. -/
def tensorPowCongrOfObjIso {X : Scheme.{0}} {L₁ L₂ : InvertibleSheaf X} (e : L₁.obj ≅ L₂.obj) :
    (m : ℕ) → (TauCeti.tensorPow L₁ m).obj ≅ (TauCeti.tensorPow L₂ m).obj
  | 0 =>
    eqToIso ((InvertibleSheaf.tensorPow_obj L₁ 0).trans (TauCeti.tensorPow_zero L₁.obj)) ≪≫
      eqToIso ((TauCeti.tensorPow_zero L₂.obj).symm.trans (InvertibleSheaf.tensorPow_obj L₂ 0).symm)
  | m + 1 =>
    eqToIso ((InvertibleSheaf.tensorPow_obj L₁ (m + 1)).trans
      ((TauCeti.tensorPow_succ L₁.obj m).trans
        (congrArg (L₁.obj ⊗ ·) (InvertibleSheaf.tensorPow_obj L₁ m).symm))) ≪≫
      tensorIso e (tensorPowCongrOfObjIso e m) ≪≫
      eqToIso ((congrArg (L₂.obj ⊗ ·) (InvertibleSheaf.tensorPow_obj L₂ m)).trans
        ((TauCeti.tensorPow_succ L₂.obj m).symm.trans
          (InvertibleSheaf.tensorPow_obj L₂ (m + 1)).symm))

/-- Canonical isomorphism `(TauCeti.tensorPow U m).obj ≅ 𝟙_ X.Modules` induced by a
trivialization `hU : U.obj ≅ 𝟙_ X.Modules`. -/
def tensorPowUnitObjIso {X : Scheme.{0}} (U : InvertibleSheaf X) (hU : U.obj ≅ (𝟙_ X.Modules : _)) :
    (m : ℕ) → (TauCeti.tensorPow U m).obj ≅ (𝟙_ X.Modules : _)
  | 0 => eqToIso ((InvertibleSheaf.tensorPow_obj U 0).trans (TauCeti.tensorPow_zero U.obj))
  | m + 1 =>
    eqToIso ((InvertibleSheaf.tensorPow_obj U (m + 1)).trans
      ((TauCeti.tensorPow_succ U.obj m).trans
        (congrArg (U.obj ⊗ ·) (InvertibleSheaf.tensorPow_obj U m).symm))) ≪≫
      tensorIso hU (tensorPowUnitObjIso U hU m) ≪≫
      leftUnitor (𝟙_ X.Modules)

/-- Canonical isomorphism `f^* (L^{⊗ m}) ≅ (f^* L)^{⊗ m}` on underlying `X.Modules`. -/
def pullbackTensorPowObjIso {X Y : Scheme.{0}} (f : X ⟶ Y) (L : InvertibleSheaf Y) :
    (m : ℕ) → (Scheme.Modules.pullback f).obj ((TauCeti.tensorPow L m).obj) ≅
      (TauCeti.tensorPow ((InvertibleSheaf.pullback f).obj L) m).obj
  | 0 =>
    (Scheme.Modules.pullback f).mapIso
      (eqToIso ((InvertibleSheaf.tensorPow_obj L 0).trans (TauCeti.tensorPow_zero L.obj))) ≪≫
      Scheme.Modules.pullbackObjUnitIso f ≪≫
      eqToIso ((TauCeti.tensorPow_zero _).symm.trans (InvertibleSheaf.tensorPow_obj _ 0).symm)
  | m + 1 =>
    (Scheme.Modules.pullback f).mapIso (eqToIso ((InvertibleSheaf.tensorPow_obj L (m + 1)).trans
      ((TauCeti.tensorPow_succ L.obj m).trans
        (congrArg (L.obj ⊗ ·) (InvertibleSheaf.tensorPow_obj L m).symm)))) ≪≫
      (Functor.Monoidal.μIso (Scheme.Modules.pullback f) L.obj (TauCeti.tensorPow L m).obj).symm ≪≫
      tensorIso (eqToIso (InvertibleSheaf.pullback_obj_obj f L).symm)
        (pullbackTensorPowObjIso f L m) ≪≫
      eqToIso ((congrArg (((InvertibleSheaf.pullback f).obj L).obj ⊗ ·)
        (InvertibleSheaf.tensorPow_obj ((InvertibleSheaf.pullback f).obj L) m)).trans
        ((TauCeti.tensorPow_succ _ m).symm.trans (InvertibleSheaf.tensorPow_obj _ (m + 1)).symm))

/-- Frobenius pullback morphism `(F_{U_k})^* (R¹ π_* 𝒪_{A_k}) ⟶ R¹ π_* 𝒪_{A_k}` in `U_k.Modules`
induced by the relative Frobenius / `Scheme.frobenius_naturality`. -/
def frobPullbackH1Of (p : ℕ) [Fact p.Prime] {U_k : Scheme.{0}} (hUk_p : (p : Γ(U_k, ⊤)) = 0)
    (A_k : AbelianScheme U_k) :
    (Scheme.Modules.pullback (U_k.frobenius p hUk_p)).obj
        ((A_k.toOver.hom.higherDirectImage 1).obj (unitMod A_k.toScheme)) ⟶
      ((A_k.toOver.hom.higherDirectImage 1).obj (unitMod A_k.toScheme)) := by
  let hAk_p : (p : Γ(A_k.toScheme, ⊤)) = 0 := Scheme.natCast_eq_zero_of_hom A_k.toOver.hom hUk_p
  let F_Uk := U_k.frobenius p hUk_p
  let F_Ak := A_k.toScheme.frobenius p hAk_p
  have hsq : F_Ak ≫ A_k.toOver.hom = A_k.toOver.hom ≫ F_Uk :=
    Scheme.frobenius_naturality hAk_p hUk_p A_k.toOver.hom
  have : QuasiCompact A_k.toOver.hom := inferInstance
  have : QuasiSeparated A_k.toOver.hom := inferInstance
  exact (higherDirectImageBaseChangeNonAffine hsq 1).app (unitMod A_k.toScheme) ≫
    (A_k.toOver.hom.higherDirectImage 1).map (Scheme.Modules.pullbackObjUnitIso F_Ak).hom

/-- 1-line Serre-duality seam on `U_k`: `det(R¹ π_* 𝒪_{A_k})∨ ≅ ω_{U_k}`. -/
abbrev TopDualHodgeIsoOf {U_k : Scheme.{0}} (g : ℕ)
    (E_k : FiniteLocallyFreeSheaf.FixedRank U_k g) (ω_Uk : InvertibleSheaf U_k) : Type _ :=
  ((FiniteLocallyFreeSheaf.determinant U_k g).obj E_k).dual.obj ≅ ω_Uk.obj

/-- Global cohomological Hasse invariant `H ∈ Γ(U_k, ω_{U_k}^{⊗ (p - 1)})` constructed from
the Frobenius pullback on `R¹ π_* 𝒪_{A_k}` (`E_k`), `det`, `frobeniusPullbackIsoTensorPow`,
dual cancellation, and `topDual`. -/
def cohomologicalHasseSectionOf (p : ℕ) [hp : Fact p.Prime] {U_k : Scheme.{0}}
    (hUk_p : (p : Γ(U_k, ⊤)) = 0) (g : ℕ) {A_k : AbelianScheme U_k}
    (E_k : FiniteLocallyFreeSheaf.FixedRank U_k g)
    (hE_eq : E_k.obj.obj = ((A_k.toOver.hom.higherDirectImage 1).obj (unitMod A_k.toScheme)))
    (ω_Uk : InvertibleSheaf U_k) (topDual : TopDualHodgeIsoOf g E_k ω_Uk) :
    Γ((TauCeti.tensorPow ω_Uk (p - 1)).obj, ⊤) := by
  let F_Uk := U_k.frobenius p hUk_p
  let L : InvertibleSheaf U_k := (FiniteLocallyFreeSheaf.determinant U_k g).obj E_k
  let E_pb : FiniteLocallyFreeSheaf.FixedRank U_k g :=
    (FiniteLocallyFreeSheaf.FixedRank.pullback F_Uk).obj E_k
  let e_pbE : E_pb.obj.obj ≅ (Scheme.Modules.pullback F_Uk).obj E_k.obj.obj :=
    eqToIso (congrArg ObjectProperty.FullSubcategory.obj
      (FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj F_Uk E_k) |>.trans
      (FiniteLocallyFreeSheaf.pullback_obj_obj F_Uk E_k.obj))
  let φ_E : E_pb ⟶ E_k :=
    ObjectProperty.homMk (ObjectProperty.homMk
      (e_pbE.hom ≫ (Scheme.Modules.pullback F_Uk).map (eqToIso hE_eq).hom ≫
        frobPullbackH1Of p hUk_p A_k ≫ (eqToIso hE_eq).inv))
  let dφ : ((FiniteLocallyFreeSheaf.determinant U_k g).obj E_pb) ⟶ L :=
    (FiniteLocallyFreeSheaf.determinant U_k g).map φ_E
  let h_L : (TauCeti.tensorPow L p).obj ⟶ L.obj :=
    (frobeniusPullbackIsoTensorPow p hUk_p L).inv ≫
      ((FiniteLocallyFreeSheaf.pullbackDeterminantIso F_Uk g).app E_k).hom.hom ≫ dφ.hom
  let e_powEq : (TauCeti.tensorPow L.dual p).obj ≅ (TauCeti.tensorPow L.dual ((p - 1) + 1)).obj :=
    eqToIso (congrArg (fun t ↦ (TauCeti.tensorPow L.dual t).obj)
      (Nat.sub_add_cancel hp.out.one_le).symm)
  let secHom : (𝟙_ U_k.Modules : U_k.Modules) ⟶ (TauCeti.tensorPow ω_Uk (p - 1)).obj :=
    (tensorPowDualEvalIso L p).inv ≫
      (whiskerRight h_L (TauCeti.tensorPow L.dual p).obj) ≫
      (whiskerLeft L.obj e_powEq.hom) ≫
      (tensorPowCancelOneDualIso L (p - 1)).hom ≫
      (tensorPowCongrOfObjIso topDual (p - 1)).hom
  exact secHom.app ⊤ (1 : Γ(U_k, ⊤))

/-- `m_pow`-th power `H^{m_pow} ∈ Γ(U_k, ω_{U_k}^{⊗ (m_pow * (p - 1))})` of the global
cohomological Hasse invariant. -/
def cohomologicalHassePowOf (p : ℕ) [Fact p.Prime] {U_k : Scheme.{0}}
    (hUk_p : (p : Γ(U_k, ⊤)) = 0) (g : ℕ) {A_k : AbelianScheme U_k}
    (E_k : FiniteLocallyFreeSheaf.FixedRank U_k g)
    (hE_eq : E_k.obj.obj = ((A_k.toOver.hom.higherDirectImage 1).obj (unitMod A_k.toScheme)))
    (ω_Uk : InvertibleSheaf U_k) (topDual : TopDualHodgeIsoOf g E_k ω_Uk) (m_pow : ℕ) :
    Γ((TauCeti.tensorPow ω_Uk (m_pow * (p - 1))).obj, ⊤) :=
  let H := cohomologicalHasseSectionOf p hUk_p g E_k hE_eq ω_Uk topDual
  let H_m : Γ((TauCeti.tensorPow (TauCeti.tensorPow ω_Uk (p - 1)) m_pow).obj, ⊤) :=
    (eqToIso (InvertibleSheaf.tensorPow_obj (TauCeti.tensorPow ω_Uk (p - 1)) m_pow).symm).hom.app ⊤
      (Scheme.Modules.tensorPowSection H m_pow)
  let e_mul : (TauCeti.tensorPow (TauCeti.tensorPow ω_Uk (p - 1)) m_pow).obj ≅
      (TauCeti.tensorPow ω_Uk ((p - 1) * m_pow)).obj :=
    (InvertibleSheaf.nonempty_tensorPow_tensorPow_iso ω_Uk (p - 1) m_pow).some
  let e_comm : (TauCeti.tensorPow ω_Uk ((p - 1) * m_pow)).obj ≅
      (TauCeti.tensorPow ω_Uk (m_pow * (p - 1))).obj :=
    eqToIso (congrArg (fun t ↦ (TauCeti.tensorPow ω_Uk t).obj) (Nat.mul_comm (p - 1) m_pow))
  (e_mul.hom ≫ e_comm.hom).app ⊤ H_m

/-- Pullback of `cohomologicalHasseSectionOf` to an affine base `Spec (.of R_tate)` trivialized
via `triv_tate : (f_tate^* ω_Uk) ≅ unitMod (Spec (.of R_tate))`. -/
def cohomologicalHasseTateEval (p : ℕ) [Fact p.Prime] {U_k : Scheme.{0}}
    (hUk_p : (p : Γ(U_k, ⊤)) = 0) (g : ℕ) {A_k : AbelianScheme U_k}
    (E_k : FiniteLocallyFreeSheaf.FixedRank U_k g)
    (hE_eq : E_k.obj.obj = ((A_k.toOver.hom.higherDirectImage 1).obj (unitMod A_k.toScheme)))
    (ω_Uk : InvertibleSheaf U_k) (topDual : TopDualHodgeIsoOf g E_k ω_Uk)
    {R_tate : Type} [CommRing R_tate]
    (f_tate : Spec (.of R_tate) ⟶ U_k)
    (triv_tate : ((InvertibleSheaf.pullback f_tate).obj ω_Uk).obj ≅ unitMod (Spec (.of R_tate))) :
    R_tate :=
  let e_tate : ((Scheme.Modules.pullback f_tate).obj ((TauCeti.tensorPow ω_Uk (p - 1)).obj)) ≅
      unitMod (Spec (.of R_tate)) :=
    pullbackTensorPowObjIso f_tate ω_Uk (p - 1) ≪≫
      tensorPowUnitObjIso ((InvertibleSheaf.pullback f_tate).obj ω_Uk) triv_tate (p - 1)
  (Scheme.ΓSpecIso (.of R_tate)).hom
    (e_tate.hom.app ⊤ (f_tate.pullbackSections ((TauCeti.tensorPow ω_Uk (p - 1)).obj) ⊤
      (cohomologicalHasseSectionOf p hUk_p g E_k hE_eq ω_Uk topDual)))

end AbstractCohomologicalHasse

section ConcreteSpecialFiberHasse

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r}
  {hpad : RMHasPadding F r 1} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r)}
  {M_T m_cyc p : ℕ} [NeZero M_T] [NeZero m_cyc] [Fact p.Prime]
  {G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M_T m_cyc}
  {hpD : ¬ p ∣ (Nat.card (RMLevelIndex P e (r * r * n)) * M_T * m_cyc)}
  [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M_T * m_cyc)]
  {S : LocalCompletionSetup (M_T * m_cyc)
    (Nat.card (RMLevelIndex P e (r * r * n)) * M_T * m_cyc) p hpD}

/-- Serre duality seam on `sfU_k pkg`: `det(R¹ π_* 𝒪_{A_k})∨ ≅ ω_{U_k}`. -/
abbrev TopDualHodgeIso (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S) : Type _ :=
  (abelianH1Det pkg).dual.obj ≅ (rmHodgeBundleSfU_k pkg).obj

/-- Global cohomological Hasse invariant `H ∈ Γ((rmHodgeBundleSfU_k pkg)^{⊗ (p - 1)}, ⊤)`
on `sfU_k pkg` for any prime `p` (including `p ∣ d_F`). -/
def cohomologicalHasseSection (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S)
    (topDual : TopDualHodgeIso pkg)
    (hUk_p : (p : Γ((sfU_k pkg).toScheme, ⊤)) = 0) :
    Γ((TauCeti.tensorPow (rmHodgeBundleSfU_k pkg) (p - 1)).obj, ⊤) :=
  cohomologicalHasseSectionOf p hUk_p (Module.finrank ℚ F) (abelianH1FixedRank pkg) rfl
    (rmHodgeBundleSfU_k pkg) topDual

/-- `m_pow`-th power `H^{m_pow} ∈ Γ((rmHodgeBundleSfU_k pkg)^{⊗ (m_pow * (p - 1))}, ⊤)`
on `sfU_k pkg`. -/
def cohomologicalHassePow (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S)
    (topDual : TopDualHodgeIso pkg) (hUk_p : (p : Γ((sfU_k pkg).toScheme, ⊤)) = 0)
    (m_pow : ℕ) :
    Γ((TauCeti.tensorPow (rmHodgeBundleSfU_k pkg) (m_pow * (p - 1))).obj, ⊤) :=
  cohomologicalHassePowOf p hUk_p (Module.finrank ℚ F) (abelianH1FixedRank pkg) rfl
    (rmHodgeBundleSfU_k pkg) topDual m_pow

end ConcreteSpecialFiberHasse

end Lib.HilbertModularForms.Silliman.HasseOdd
