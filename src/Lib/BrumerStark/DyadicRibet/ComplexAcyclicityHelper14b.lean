module

public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper11
public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper14
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

section BarWordBase

def barWordBase : ∀ (n : ℕ), (Fin n → Fin 2) → RationalGL2.BMod ℤ
  | 0, _ => RationalGL2.trivialB ℤ
  | n + 1, s =>
    RationalGL2.tensorB ℤ (barWordBase n (Fin.init s))
      (if s (Fin.last n) = 0 then VmatDual else RationalGL2.charModule ℤ (-1) 1)

def barWordIdx : ∀ (n : ℕ), (Fin n → Fin 2) → Type
  | 0, _ => PUnit.{1}
  | n + 1, s => barWordIdx n (Fin.init s) × (if s (Fin.last n) = 0 then Fin 2 else PUnit.{1})

instance instFintypeBarWordStepIdx : ∀ c : Fin 2, Fintype (if c = 0 then Fin 2 else PUnit.{1})
  | ⟨0, _⟩ => inferInstanceAs (Fintype (Fin 2))
  | ⟨1, _⟩ => inferInstanceAs (Fintype PUnit.{1})

instance instDecidableEqBarWordStepIdx :
    ∀ c : Fin 2, DecidableEq (if c = 0 then Fin 2 else PUnit.{1})
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq (Fin 2))
  | ⟨1, _⟩ => inferInstanceAs (DecidableEq PUnit.{1})

instance instFintypeBarWordIdx : ∀ (n : ℕ) (s : Fin n → Fin 2), Fintype (barWordIdx n s)
  | 0, _ => inferInstanceAs (Fintype PUnit.{1})
  | n + 1, s =>
    @instFintypeProd _ _ (instFintypeBarWordIdx n (Fin.init s))
      (instFintypeBarWordStepIdx (s (Fin.last n)))

instance instDecidableEqBarWordIdx : ∀ (n : ℕ) (s : Fin n → Fin 2), DecidableEq (barWordIdx n s)
  | 0, _ => inferInstanceAs (DecidableEq PUnit.{1})
  | n + 1, s =>
    @instDecidableEqProd _ _ (instDecidableEqBarWordIdx n (Fin.init s))
      (instDecidableEqBarWordStepIdx (s (Fin.last n)))

def barWordStepBasis : ∀ c : Fin 2,
    Module.Basis (if c = 0 then Fin 2 else PUnit.{1}) ℤ
      (↥(if c = 0 then VmatDual else RationalGL2.charModule ℤ (-1) 1 : RationalGL2.BMod ℤ))
  | ⟨0, _⟩ => bVmatDual
  | ⟨1, _⟩ => charModuleBasisR ℤ (-1) 1

def trivialBBasis : Module.Basis PUnit.{1} ℤ (RationalGL2.trivialB ℤ) :=
  Module.Basis.singleton PUnit.{1} ℤ

lemma trivialBBasis_apply (u : PUnit.{1}) :
    trivialBBasis u = ((1 : ℤ) : ↥(RationalGL2.trivialB ℤ)) :=
  Module.Basis.singleton_apply PUnit.{1} ℤ u

def barWordBaseBasis : ∀ (n : ℕ) (s : Fin n → Fin 2),
    Module.Basis (barWordIdx n s) ℤ (barWordBase n s)
  | 0, _ => trivialBBasis
  | n + 1, s => tensorBBasis (barWordBaseBasis n (Fin.init s)) (barWordStepBasis (s (Fin.last n)))

def cBarWordStep : ∀ c : Fin 2,
    (if c = 0 then Fin 2 else PUnit.{1}) → (if c = 0 then Fin 2 else PUnit.{1}) → RationalGL2.OB ℤ
  | ⟨0, _⟩ => cVmatDual
  | ⟨1, _⟩ => fun _ _ ↦ (RationalGL2.weightChar ℤ (-1) 1 : RationalGL2.OB ℤ)

lemma coactB_barWordStep : ∀ (c : Fin 2) (x : if c = 0 then Fin 2 else PUnit.{1}),
    coactB (if c = 0 then VmatDual else RationalGL2.charModule ℤ (-1) 1) (barWordStepBasis c x) =
      ∑ y : (if c = 0 then Fin 2 else PUnit.{1}),
        bTmul (M := if c = 0 then VmatDual else RationalGL2.charModule ℤ (-1) 1)
          (barWordStepBasis c y) (cBarWordStep c x y)
  | ⟨0, _⟩, x => coactB_VmatDual x
  | ⟨1, _⟩, x => by
    let x' : PUnit.{1} := x
    change coactB (RationalGL2.charModule ℤ (-1) 1) (charModuleBasisR ℤ (-1) 1 x') =
      ∑ y : PUnit.{1}, bTmul (M := RationalGL2.charModule ℤ (-1) 1)
        (charModuleBasisR ℤ (-1) 1 y) (RationalGL2.weightChar ℤ (-1) 1 : RationalGL2.OB ℤ)
    rw [Fintype.sum_unique, charModuleBasisR_apply, charModuleBasisR_apply]
    exact coactB_charModule (-1) 1 1

def cBarWord : ∀ (n : ℕ) (s : Fin n → Fin 2),
    barWordIdx n s → barWordIdx n s → RationalGL2.OB ℤ
  | 0, _, _, _ => 1
  | n + 1, s, p, q => cBarWord n (Fin.init s) p.1 q.1 * cBarWordStep (s (Fin.last n)) p.2 q.2

lemma coactB_trivialB_oneR (R : Type) [CommRing R] :
    coactB (RationalGL2.trivialB R) (1 : R) =
      bTmul (M := RationalGL2.trivialB R) (1 : R) (1 : RationalGL2.OB R) :=
  TauCeti.Comodule.trivial_coact_apply (1 : R)

lemma coactB_barWordBaseBasis : ∀ (n : ℕ) (s : Fin n → Fin 2) (x : barWordIdx n s),
    coactB (barWordBase n s) (barWordBaseBasis n s x) =
      ∑ y : barWordIdx n s, bTmul (barWordBaseBasis n s y) (cBarWord n s x y)
  | 0, _, PUnit.unit => by
    change coactB (RationalGL2.trivialB ℤ) (trivialBBasis PUnit.unit) =
      ∑ y : PUnit.{1}, bTmul (M := RationalGL2.trivialB ℤ) (trivialBBasis y) (1 : RationalGL2.OB ℤ)
    rw [Fintype.sum_unique, trivialBBasis_apply]
    exact coactB_trivialB_oneR ℤ
  | n + 1, s, (x₁, x₂) => by
    change coactB (RationalGL2.tensorB ℤ (barWordBase n (Fin.init s)) _)
      (tensorBBasis (barWordBaseBasis n (Fin.init s)) (barWordStepBasis (s (Fin.last n))) (x₁, x₂)) = _
    rw [tensorBBasis_apply]
    have h := coactB_tensorB_tmul_sum
      (M := barWordBase n (Fin.init s))
      (N := if s (Fin.last n) = 0 then VmatDual else RationalGL2.charModule ℤ (-1) 1)
      (barWordBaseBasis n (Fin.init s) x₁) (barWordStepBasis (s (Fin.last n)) x₂)
      Finset.univ Finset.univ
      (barWordBaseBasis n (Fin.init s)) (cBarWord n (Fin.init s) x₁)
      (barWordStepBasis (s (Fin.last n))) (cBarWordStep (s (Fin.last n)) x₂)
      (coactB_barWordBaseBasis n (Fin.init s) x₁) (coactB_barWordStep (s (Fin.last n)) x₂)
    rw [h]
    change _ = ∑ y : barWordIdx n (Fin.init s) × (if s (Fin.last n) = 0 then Fin 2 else PUnit.{1}),
      bTmul (M := barWordBase (n + 1) s)
        (tensorBBasis (barWordBaseBasis n (Fin.init s)) (barWordStepBasis (s (Fin.last n))) y)
        (cBarWord (n + 1) s (x₁, x₂) y)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ ?_
    rw [tensorBBasis_apply]; rfl

end BarWordBase

section BRSummandIsos

def vmatIsoScriptV : Vmat ≅ scriptV ℤ := by
  let e0 := (RationalGL2.resB ℤ).mapIso
    (Classical.choice (RationalGL2.stdDualObj_iso_std_tensor_detInv ℤ))
  let e1 := (e0.trans (resBTensorIso ℤ _ _)).trans (tensorBMapIso ℤ (Iso.refl _) (resBDetPowIso ℤ (-1)))
  exact (tensorBMapIso ℤ e1 (Iso.refl _)).trans ((tensorBAssoc ℤ _ _ _).trans
    (tensorBMapIso ℤ (Iso.refl _) ((charModuleMulIso ℤ (-1) (-1) 1 0).trans (eqToIso (by norm_num)))))

def vmatTensorDualIsoAd :
    RationalGL2.tensorB ℤ Vmat VmatDual ≅ (RationalGL2.resB ℤ).obj (RationalGL2.adObj ℤ) :=
  (tensorBFourSwap ℤ _ _ _ _).trans
    ((tensorBMapIso ℤ ((tensorBComm ℤ _ _).trans (resBTensorIso ℤ _ _).symm)
      ((charModuleMulIso ℤ 1 0 (-1) 0).trans ((eqToIso (by norm_num)).trans
        (charModuleZeroIso ℤ)))).trans (tensorBRid ℤ _))

def vmatTensorSelfIsoAdTwist :
    RationalGL2.tensorB ℤ Vmat Vmat ≅
      RationalGL2.bTwist ℤ ((RationalGL2.resB ℤ).obj (RationalGL2.adObj ℤ)) 1 :=
  (tensorBMapIso ℤ vmatIsoScriptV vmatIsoScriptV).trans
    (Classical.choice scriptV_tensor_self_iso_ad_twist)

def tensorPowBAddIso (M : RationalGL2.BMod ℤ) : ∀ a b : ℕ,
    tensorPowB ℤ M (a + b) ≅ RationalGL2.tensorB ℤ (tensorPowB ℤ M a) (tensorPowB ℤ M b)
  | 0, b =>
    ((eqToIso (congrArg (tensorPowB ℤ M) (Nat.zero_add b))).trans (tensorBRid ℤ _).symm).trans
      (tensorBComm ℤ _ _)
  | a + 1, b =>
    (eqToIso (congrArg (tensorPowB ℤ M) (Nat.succ_add a b))).trans
      ((tensorBMapIso ℤ (Iso.refl M) (tensorPowBAddIso M a b)).trans (tensorBAssoc ℤ _ _ _).symm)

def brSummandIso : ∀ (n : ℕ) (s : Fin n → Fin 2),
    RationalGL2.tensorB ℤ
      (RationalGL2.tensorB ℤ (barWordBase n s)
        (tensorPowB ℤ Vmat (Lib.General.Algebra.Determinantal.barWeight2 s)))
      (RationalGL2.charModule ℤ (-1) 1) ≅
    (RationalGL2.resB ℤ).obj (adTensorPow ℤ (n + 1))
  | 0, _ => by
    have hV2 : tensorPowB ℤ Vmat 2 ≅ RationalGL2.tensorB ℤ Vmat Vmat :=
      tensorBMapIso ℤ (Iso.refl Vmat) (tensorBRid ℤ Vmat)
    have h0 : RationalGL2.tensorB ℤ (RationalGL2.trivialB ℤ) (tensorPowB ℤ Vmat 2) ≅
        RationalGL2.tensorB ℤ Vmat Vmat :=
      (tensorBComm ℤ _ _).trans ((tensorBRid ℤ _).trans hV2)
    have h1 := (tensorBMapIso ℤ h0 (Iso.refl (RationalGL2.charModule ℤ (-1) 1))).trans
      (tensorBMapIso ℤ vmatTensorSelfIsoAdTwist (Iso.refl (RationalGL2.charModule ℤ (-1) 1)))
    have h2 : RationalGL2.tensorB ℤ
        (RationalGL2.bTwist ℤ ((RationalGL2.resB ℤ).obj (RationalGL2.adObj ℤ)) 1)
        (RationalGL2.charModule ℤ (-1) 1) ≅
        (RationalGL2.resB ℤ).obj (RationalGL2.adObj ℤ) :=
      (tensorBAssoc ℤ _ _ _).trans ((tensorBMapIso ℤ (Iso.refl _)
        ((charModuleMulIso ℤ 1 (-1) (-1) 1).trans ((eqToIso (by norm_num)).trans
          (charModuleZeroIso ℤ)))).trans (tensorBRid ℤ _))
    have h3 : (RationalGL2.resB ℤ).obj (RationalGL2.adObj ℤ) ≅
        (RationalGL2.resB ℤ).obj (adTensorPow ℤ 1) :=
      ((tensorBRid ℤ _).symm.trans (tensorBMapIso ℤ (Iso.refl _) (resBTrivialIso ℤ).symm)).trans
        (resBTensorIso ℤ _ _).symm
    exact h1.trans (h2.trans h3)
  | n + 1, s => by
    let ih := brSummandIso n (Fin.init s)
    let c := s (Fin.last n)
    have hpow := tensorPowBAddIso Vmat (Lib.General.Algebra.Determinantal.barWeight2 (Fin.init s))
      (c.val + 1)
    have hswap : RationalGL2.tensorB ℤ
        (RationalGL2.tensorB ℤ (barWordBase (n + 1) s)
          (tensorPowB ℤ Vmat (Lib.General.Algebra.Determinantal.barWeight2 s)))
        (RationalGL2.charModule ℤ (-1) 1) ≅
      RationalGL2.tensorB ℤ
        (RationalGL2.tensorB ℤ
          (RationalGL2.tensorB ℤ (barWordBase n (Fin.init s))
            (tensorPowB ℤ Vmat (Lib.General.Algebra.Determinantal.barWeight2 (Fin.init s))))
          (RationalGL2.charModule ℤ (-1) 1))
        (RationalGL2.tensorB ℤ
          (if c = 0 then VmatDual else RationalGL2.charModule ℤ (-1) 1)
          (tensorPowB ℤ Vmat (c.val + 1))) :=
      (tensorBMapIso ℤ ((tensorBMapIso ℤ (Iso.refl _) hpow).trans (tensorBFourSwap ℤ _ _ _ _))
        (Iso.refl _)).trans
        ((tensorBAssoc ℤ _ _ _).trans
          ((tensorBMapIso ℤ (Iso.refl _) (tensorBComm ℤ _ _)).trans (tensorBAssoc ℤ _ _ _).symm))
    have hstep : RationalGL2.tensorB ℤ
        (if c = 0 then VmatDual else RationalGL2.charModule ℤ (-1) 1)
        (tensorPowB ℤ Vmat (c.val + 1)) ≅
      (RationalGL2.resB ℤ).obj (RationalGL2.adObj ℤ) := by
      rcases c with ⟨v, hv⟩
      match v, hv with
      | 0, _ =>
        exact (tensorBMapIso ℤ (Iso.refl VmatDual) (tensorBRid ℤ Vmat)).trans
          ((tensorBComm ℤ VmatDual Vmat).trans vmatTensorDualIsoAd)
      | 1, _ =>
        have hV2 : tensorPowB ℤ Vmat 2 ≅ RationalGL2.tensorB ℤ Vmat Vmat :=
          tensorBMapIso ℤ (Iso.refl Vmat) (tensorBRid ℤ Vmat)
        exact (tensorBMapIso ℤ (Iso.refl _) (hV2.trans vmatTensorSelfIsoAdTwist)).trans
          ((tensorBComm ℤ _ _).trans ((tensorBAssoc ℤ _ _ _).trans
            ((tensorBMapIso ℤ (Iso.refl _)
              ((charModuleMulIso ℤ 1 (-1) (-1) 1).trans ((eqToIso (by norm_num)).trans
                (charModuleZeroIso ℤ)))).trans (tensorBRid ℤ _))))
    exact hswap.trans ((tensorBMapIso ℤ ih hstep).trans
      ((tensorBComm ℤ _ _).trans (resBTensorIso ℤ _ _).symm))

end BRSummandIsos

end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
