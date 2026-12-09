module

public import Lib.HilbertModularForms.Geometry.DelignePappas.LocalModelDef
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Basic
public import TauCeti.AlgebraicGeometry.Scheme.CohenMacaulay
import Lib.HilbertModularForms.Geometry.DelignePappas.ChartFlatSyntomic
import Lib.HilbertModularForms.Geometry.DelignePappas.LocalModelFunctoriality
import Lib.HilbertModularForms.Geometry.DelignePappas.LocalModelProd
import Lib.HilbertModularForms.Geometry.DelignePappas.RamifiedChartCover
import Lib.HilbertModularForms.Geometry.DelignePappas.UnramifiedEisenstein
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.CohenMacaulay
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Descent
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension

/-!
# Global Flatness, Local Complete Intersection, and Cohen–Macaulayness

Globalizes `isStandardSyntomic_dpChartRing` via `exists_affineOpenCover_dpLocalModel_adjoinRoot`
and fpqc descent along `ℤ_[p] → W` (`exists_unramified_eisenstein_splitting`) to deduce
syntomicity (flat LCI of relative dimension `g`), flatness, pure relative dimension `g`, and
Cohen–Macaulayness for both `DPLocalModel F p` and `DPLocalModelSpecialFiber F p`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TensorProduct Polynomial
open TauCeti TauCeti.AlgebraicGeometry NumberField

namespace Lib.HilbertModularForms.Geometry.DelignePappas

universe u

/-- For a monic polynomial `E ∈ R[T]` of degree `e`, `dpLocalModel R (AdjoinRoot E) e ⟶ Spec R` is
syntomic of relative dimension `e`. -/
theorem syntomic_dpLocalModel_adjoinRoot {R : Type u} [CommRing R] {E : Polynomial R} {e : ℕ}
    (hE : E.Monic) (hdeg : E.natDegree = e) :
    SyntomicOfRelativeDimension e (dpLocalModelToSpec R (AdjoinRoot E) e) := by
  obtain ⟨U, hU, hchart⟩ := exists_affineOpenCover_dpLocalModel_adjoinRoot hE hdeg
  refine IsZariskiLocalAtSource.of_iSup_eq_top U hU fun r ↦ ?_
  obtain ⟨iso, hiso⟩ := hchart r
  have hr : r.val + (e - r.val) = e := Nat.add_sub_of_le (Nat.lt_succ_iff.mp r.isLt)
  have hstd : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension e R
      (DPChartRing E r.val (e - r.val)) :=
    Eq.subst (motive := fun d ↦
      TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension d R (DPChartRing E r.val (e - r.val)))
      hr (isStandardSyntomic_dpChartRing hE (hdeg.trans hr.symm))
  have hspec : SyntomicOfRelativeDimension e
      (Spec.map (CommRingCat.ofHom (algebraMap R (DPChartRing E r.val (e - r.val))))) :=
    @syntomicOfRelativeDimension_SpecMap e R _ _ _ _ hstd
  rw [← hiso] at hspec
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @SyntomicOfRelativeDimension e)
    iso.hom _).mp hspec

private lemma syntomic_dpLocalModel_pi {R : Type u} [CommRing R] [Nontrivial R] :
    ∀ {n : ℕ} (E : Fin (n + 1) → Polynomial R), (∀ i, (E i).Monic) →
      SyntomicOfRelativeDimension (∑ i, (E i).natDegree)
        (dpLocalModelToSpec R (∀ i, AdjoinRoot (E i)) (∑ i, (E i).natDegree))
  | 0, E, hE => by
    have hsum : (∑ i : Fin 1, (E i).natDegree) = (E 0).natDegree := Fin.sum_univ_one _
    let eAlg : (∀ i : Fin 1, AdjoinRoot (E i)) ≃ₐ[R] AdjoinRoot (E 0) :=
      { toFun f := f 0
        invFun x i := Fin.cases x (fun j ↦ Fin.elim0 j) i
        left_inv f := funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.elim0 j) i
        right_inv _ := rfl
        map_mul' _ _ := rfl
        map_add' _ _ := rfl
        commutes' _ := rfl }
    obtain ⟨iso, hiso⟩ := exists_iso_dpLocalModel_of_algEquiv eAlg (E 0).natDegree
    rw [hsum, ← hiso]
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @SyntomicOfRelativeDimension _)
      iso.hom _).mpr (syntomic_dpLocalModel_adjoinRoot (hE 0) rfl)
  | n + 1, E, hE => by
    let A₁ := AdjoinRoot (E 0)
    let A₂ := ∀ j : Fin (n + 1), AdjoinRoot (E j.succ)
    let g₁ := (E 0).natDegree
    let g₂ := ∑ j : Fin (n + 1), (E j.succ).natDegree
    have hsum : (∑ i : Fin (n + 2), (E i).natDegree) = g₁ + g₂ := Fin.sum_univ_succ _
    let eAlg : (∀ i : Fin (n + 2), AdjoinRoot (E i)) ≃ₐ[R] A₁ × A₂ :=
      { toFun f := (f 0, fun j ↦ f j.succ)
        invFun p := Fin.cons p.1 p.2
        left_inv f := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv _ := rfl
        map_mul' _ _ := rfl
        map_add' _ _ := rfl
        commutes' _ := rfl }
    have : Module.Finite R A₁ := (hE 0).finite_adjoinRoot
    have : Module.Free R A₁ := (hE 0).free_adjoinRoot
    have : ∀ j : Fin (n + 1), Module.Finite R (AdjoinRoot (E j.succ)) :=
      fun j ↦ (hE j.succ).finite_adjoinRoot
    have : ∀ j : Fin (n + 1), Module.Free R (AdjoinRoot (E j.succ)) :=
      fun j ↦ (hE j.succ).free_adjoinRoot
    have : Module.Finite R A₂ := Module.Finite.pi
    have : Module.Free R A₂ := Module.Free.pi R _
    have h₁ : Module.finrank R A₁ = g₁ := by
      rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasis' (hE 0)).basis, Fintype.card_fin]
      rfl
    have h₂ : Module.finrank R A₂ = g₂ := by
      rw [Module.finrank_pi_fintype]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasis' (hE j.succ)).basis, Fintype.card_fin]
      rfl
    obtain ⟨iso₁, hiso₁⟩ := exists_iso_dpLocalModel_of_algEquiv eAlg (g₁ + g₂)
    obtain ⟨iso₂, hiso₂⟩ := exists_iso_dpLocalModel_prod (R := R) (A₁ := A₁) (A₂ := A₂) g₁ g₂ h₁ h₂
    have hf₁ : SyntomicOfRelativeDimension g₁ (dpLocalModelToSpec R A₁ g₁) :=
      syntomic_dpLocalModel_adjoinRoot (hE 0) rfl
    have hf₂ : SyntomicOfRelativeDimension g₂ (dpLocalModelToSpec R A₂ g₂) :=
      syntomic_dpLocalModel_pi (fun j ↦ E j.succ) (fun j ↦ hE j.succ)
    have hpb : SyntomicOfRelativeDimension (g₂ + g₁)
        (pullback.fst (dpLocalModelToSpec R A₁ g₁) (dpLocalModelToSpec R A₂ g₂) ≫
          dpLocalModelToSpec R A₁ g₁) :=
      syntomicOfRelativeDimension_comp _ _ _
    rw [Nat.add_comm] at hpb
    rw [hsum, ← hiso₁]
    refine (MorphismProperty.cancel_left_of_respectsIso (P := @SyntomicOfRelativeDimension _)
      iso₁.hom _).mpr ?_
    rw [← hiso₂]
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @SyntomicOfRelativeDimension _)
      iso₂.hom _).mpr hpb

private lemma isScalarTower_int (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] :
    IsScalarTower ℤ R S :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)

/-- `DPLocalModel F p ⟶ Spec ℤ_[p]` is syntomic (flat LCI) of relative dimension `g = [F : ℚ]`
for every totally real number field `F` and every prime `p` (including `p = 2` and `p ∣ d_F`). -/
theorem syntomic_DPLocalModel (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] :
    SyntomicOfRelativeDimension (Module.finrank ℚ F) (DPLocalModelToSpec F p) := by
  obtain ⟨W, _, _, _, _, _, _, _, ι, _, E, ⟨eSplit⟩, hsum⟩ :=
    exists_unramified_eisenstein_splitting F p
  have : IsScalarTower ℤ ℤ_[p] W := isScalarTower_int ℤ_[p] W
  have : Module.Finite ℤ_[p] (ℤ_[p] ⊗[ℤ] 𝓞 F) := inferInstance
  have : Module.Free ℤ_[p] (ℤ_[p] ⊗[ℤ] 𝓞 F) := inferInstance
  obtain ⟨f, hpb⟩ := exists_isPullback_dpLocalModel_baseChange (R := ℤ_[p]) (R' := W)
    (A := ℤ_[p] ⊗[ℤ] 𝓞 F) (Module.finrank ℚ F)
  have hcard_pos : 0 < Fintype.card ι := by
    by_contra h0
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0)
    have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
    simp at hsum
    omega
  let n := Fintype.card ι - 1
  have hcard : Fintype.card ι = n + 1 := (Nat.succ_pred_eq_of_pos hcard_pos).symm
  let eι : ι ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hcard
  let eBase : (W ⊗[ℤ_[p]] (ℤ_[p] ⊗[ℤ] 𝓞 F)) ≃ₐ[W]
      (∀ j : Fin (n + 1), AdjoinRoot (E (eι.symm j)).poly) :=
    (Algebra.TensorProduct.cancelBaseChange ℤ ℤ_[p] W W (𝓞 F)).trans
      (eSplit.trans (AlgEquiv.piCongrLeft' W (fun i ↦ AdjoinRoot (E i).poly) eι))
  obtain ⟨iso, hiso⟩ := exists_iso_dpLocalModel_of_algEquiv eBase (Module.finrank ℚ F)
  have hsum' : (∑ j : Fin (n + 1), (E (eι.symm j)).poly.natDegree) = Module.finrank ℚ F := by
    rw [Equiv.sum_comp eι.symm (fun i ↦ (E i).poly.natDegree), hsum]
  have hsynW : SyntomicOfRelativeDimension (Module.finrank ℚ F)
      (dpLocalModelToSpec W (W ⊗[ℤ_[p]] (ℤ_[p] ⊗[ℤ] 𝓞 F)) (Module.finrank ℚ F)) := by
    rw [← hiso]
    refine (MorphismProperty.cancel_left_of_respectsIso (P := @SyntomicOfRelativeDimension _)
      iso.hom _).mpr ?_
    rw [← hsum']
    exact syntomic_dpLocalModel_pi (fun j ↦ (E (eι.symm j)).poly) (fun j ↦ (E (eι.symm j)).monic)
  let Q : MorphismProperty Scheme.{0} := @Surjective ⊓ @Flat ⊓ @QuasiCompact
  have hg : Q (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] W))) :=
    ⟨⟨TauCeti.surjective_specAlgebraMap ℤ_[p] W, TauCeti.flat_specAlgebraMap ℤ_[p] W⟩,
      inferInstance⟩
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (P := @SyntomicOfRelativeDimension (Module.finrank ℚ F)) (Q := Q) hpb.flip hg hsynW

/-- `DPLocalModel F p` is flat over `Spec ℤ_[p]`. -/
theorem flat_DPLocalModel (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] :
    Flat (DPLocalModelToSpec F p) :=
  have := syntomic_DPLocalModel F p
  SyntomicOfRelativeDimension.flat (Module.finrank ℚ F) (DPLocalModelToSpec F p)

/-- `DPLocalModel F p` has pure relative dimension `g = [F : ℚ]` over `Spec ℤ_[p]`. -/
theorem pureRelativeDimension_DPLocalModel (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] :
    PureRelativeDimension (Module.finrank ℚ F) (DPLocalModelToSpec F p) :=
  have := syntomic_DPLocalModel F p
  PureRelativeDimension.of_syntomicOfRelativeDimension (DPLocalModelToSpec F p)

/-- The mod-`p` special fiber `DPLocalModelSpecialFiber F p ⟶ Spec (ZMod p)` is syntomic (LCI)
of relative dimension `g = [F : ℚ]`. -/
theorem syntomic_DPLocalModelSpecialFiber (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] :
    SyntomicOfRelativeDimension (Module.finrank ℚ F) (DPLocalModelSpecialFiberToSpec F p) := by
  let : Algebra ℤ_[p] (ZMod p) := (PadicInt.toZMod (p := p)).toAlgebra
  have : IsScalarTower ℤ ℤ_[p] (ZMod p) := isScalarTower_int ℤ_[p] (ZMod p)
  have : Module.Finite ℤ_[p] (ℤ_[p] ⊗[ℤ] 𝓞 F) := inferInstance
  have : Module.Free ℤ_[p] (ℤ_[p] ⊗[ℤ] 𝓞 F) := inferInstance
  obtain ⟨f, hpb⟩ := exists_isPullback_dpLocalModel_baseChange (R := ℤ_[p]) (R' := ZMod p)
    (A := ℤ_[p] ⊗[ℤ] 𝓞 F) (Module.finrank ℚ F)
  let eAlg : (ZMod p ⊗[ℤ] 𝓞 F) ≃ₐ[ZMod p] (ZMod p ⊗[ℤ_[p]] (ℤ_[p] ⊗[ℤ] 𝓞 F)) :=
    (Algebra.TensorProduct.cancelBaseChange ℤ ℤ_[p] (ZMod p) (ZMod p) (𝓞 F)).symm
  obtain ⟨iso, hiso⟩ := exists_iso_dpLocalModel_of_algEquiv eAlg (Module.finrank ℚ F)
  have := syntomic_DPLocalModel F p
  have hsyn : SyntomicOfRelativeDimension (Module.finrank ℚ F)
      (dpLocalModelToSpec (ZMod p) (ZMod p ⊗[ℤ_[p]] (ℤ_[p] ⊗[ℤ] 𝓞 F)) (Module.finrank ℚ F)) :=
    MorphismProperty.of_isPullback hpb (syntomic_DPLocalModel F p)
  change SyntomicOfRelativeDimension (Module.finrank ℚ F)
    (dpLocalModelToSpec (ZMod p) (ZMod p ⊗[ℤ] 𝓞 F) (Module.finrank ℚ F))
  rw [← hiso]
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @SyntomicOfRelativeDimension _)
    iso.hom _).mpr hsyn

/-- `DPLocalModel F p` is a Cohen–Macaulay scheme. -/
theorem isCohenMacaulay_DPLocalModel (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] :
    (DPLocalModel F p).IsCohenMacaulay := by
  have := syntomic_DPLocalModel F p
  have : (Spec (.of ℤ_[p])).IsCohenMacaulay :=
    (Scheme.isCohenMacaulay_Spec_iff _).mpr inferInstance
  exact Scheme.IsCohenMacaulay.of_syntomic (n := Module.finrank ℚ F) (DPLocalModelToSpec F p)

/-- The mod-`p` special fiber `DPLocalModelSpecialFiber F p` is a Cohen–Macaulay scheme. -/
theorem isCohenMacaulay_DPLocalModelSpecialFiber (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] :
    (DPLocalModelSpecialFiber F p).IsCohenMacaulay := by
  have := syntomic_DPLocalModelSpecialFiber F p
  have : (Spec (.of (ZMod p))).IsCohenMacaulay :=
    (Scheme.isCohenMacaulay_Spec_iff _).mpr inferInstance
  exact Scheme.IsCohenMacaulay.of_syntomic (n := Module.finrank ℚ F)
    (DPLocalModelSpecialFiberToSpec F p)

end Lib.HilbertModularForms.Geometry.DelignePappas
