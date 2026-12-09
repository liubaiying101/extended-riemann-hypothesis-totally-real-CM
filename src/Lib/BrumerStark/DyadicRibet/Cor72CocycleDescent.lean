module

public import Lib.BrumerStark.DyadicRibet.Cor72Algebra
public import Lib.BrumerStark.DyadicRibet.Cor72GaloisSetup
public import Lib.BrumerStark.Interface.IndistinguishableRibet
import Lib.BrumerStark.DyadicRibet.Cor72CocycleDescentHelper3
import Lib.BrumerStark.DyadicRibet.Cor72CocycleDescentHelper4
import Mathlib.Tactic.Lemma

/-!
# BS2 Corollary 7.2: Mod-`I` Cocycle Descent, `RW.cocycleHom`, and Fitting Inclusion over `R_hi(O₀)`

Reduces an `IndistinguishableRibetDatum` modulo `I = ker E.φ` to `N̄ := N / I N`, equips `N̄`
with its `#`-twisted `R`-module structure `N̄^#`, descends `κ̄` to a finite Galois extension `L / F`
containing `H`, verifies conditions (1)–(4) of `RW.cocycleHom` (`BS2` Thm 3.5, `L331–338`), and
concludes `Fitt_R(R ⊗ ∇)^# ⊆ (E.x)` (`BS2` Cor. 7.2, `L531–532`).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative Matrix

namespace Lib.BrumerStark.DyadicRibet

section ModIReduction

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]
  {D : DyadicData F H} {Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)}
  (E : DyadicCongruenceDatum F H D Θ_sharp)
  [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω]
  {G : DyadicGaloisRepDatum E} {v₀ : DyadicPlaceIdx D}

/-- The mod-`I` quotient module `N̄ := N / I N` (`BS2` L531). -/
abbrev NBar (Drib : IndistinguishableRibetDatum E.Hecke (dyadicEisensteinIdeal E) G.ρ
    (dyadicCycChar E) (dyadicTautChar E) dyadicDecompGroup v₀) : Type :=
  Drib.N ⧸ (dyadicEisensteinIdeal E • (⊤ : Submodule E.Hecke Drib.N))

/-- Wrapper structure on `N̄` carrying the `#`-twisted `R`- and `ℤ[G]`-module structures
(avoiding typeclass diamonds with the original `E.Hecke`-action). -/
@[ext]
structure NBarSharp (Drib : IndistinguishableRibetDatum E.Hecke (dyadicEisensteinIdeal E) G.ρ
    (dyadicCycChar E) (dyadicTautChar E) dyadicDecompGroup v₀) : Type where
  val : NBar E Drib

namespace NBarSharp

variable {E} {Drib : IndistinguishableRibetDatum E.Hecke (dyadicEisensteinIdeal E) G.ρ
    (dyadicCycChar E) (dyadicTautChar E) dyadicDecompGroup v₀}

instance : Zero (NBarSharp E Drib) := ⟨⟨0⟩⟩
instance : Add (NBarSharp E Drib) := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩
instance : Neg (NBarSharp E Drib) := ⟨fun a ↦ ⟨-a.val⟩⟩
instance : Sub (NBarSharp E Drib) := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩
instance : SMul ℕ (NBarSharp E Drib) := ⟨fun n a ↦ ⟨n • a.val⟩⟩
instance : SMul ℤ (NBarSharp E Drib) := ⟨fun n a ↦ ⟨n • a.val⟩⟩

instance : AddCommGroup (NBarSharp E Drib) :=
  Function.Injective.addCommGroup NBarSharp.val (fun _ _ h ↦ NBarSharp.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `#`-twisted `R = dyadicHiRingOver F H E.O₀ D.τ`-action on `NBarSharp`: `r • x = r^# •_orig x`. -/
instance : Module (dyadicHiRingOver F H E.O₀ D.τ) (NBarSharp E Drib) :=
  letI : Module (dyadicHiRingOver F H E.O₀ D.τ) (NBar E Drib) :=
    Module.compHom (NBar E Drib) (algebraMap (dyadicHiRingOver F H E.O₀ D.τ) E.Hecke)
  letI : Module (dyadicHiRingOver F H E.O₀ D.τ) (NBar E Drib) :=
    Module.compHom (NBar E Drib) (dyadicHiRingInvolution F H E.O₀ D.τ).toRingHom
  { smul := fun r a ↦ ⟨r • a.val⟩
    one_smul := fun a ↦ NBarSharp.ext (one_smul _ a.val)
    mul_smul := fun r s a ↦ NBarSharp.ext (mul_smul r s a.val)
    smul_zero := fun r ↦ NBarSharp.ext (smul_zero r)
    smul_add := fun r a b ↦ NBarSharp.ext (smul_add r a.val b.val)
    add_smul := fun r s a ↦ NBarSharp.ext (add_smul r s a.val)
    zero_smul := fun a ↦ NBarSharp.ext (zero_smul _ a.val) }

/-- Induced `ℤ[G]`-module structure on `NBarSharp` making `g ∈ G` act by `ψ(g)⁻¹`. -/
instance : Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (NBarSharp E Drib) :=
  Module.compHom (NBarSharp E Drib)
    (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRingOver F H E.O₀ D.τ))

instance : IsScalarTower (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRingOver F H E.O₀ D.τ)
    (NBarSharp E Drib) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

end NBarSharp

/-- The reduced cocycle `κ̄ : Gal(Ω/F) → N̄^#` (`BS2` L531). -/
def kappaBar (Drib : IndistinguishableRibetDatum E.Hecke (dyadicEisensteinIdeal E) G.ρ
    (dyadicCycChar E) (dyadicTautChar E) dyadicDecompGroup v₀) (g : Gal(New.Ω/F)) :
    NBarSharp E Drib :=
  ⟨Submodule.Quotient.mk (ribetCocycle G.ρ (dyadicTautChar E) Drib.lam g)⟩

theorem kappaBar_mul_of_mem {Drib : IndistinguishableRibetDatum E.Hecke (dyadicEisensteinIdeal E) G.ρ
    (dyadicCycChar E) (dyadicTautChar E) dyadicDecompGroup v₀} {g h : Gal(New.Ω/F)}
    (hg : AlgEquiv.restrictNormalHom H g = 1 ∧ kappaBar E Drib g = 0)
    (hh : AlgEquiv.restrictNormalHom H h = 1 ∧ kappaBar E Drib h = 0) :
    kappaBar E Drib (g * h) = 0 :=
  NBarSharp.ext <| Cor72CocycleDescentHelper.kappaBarVal_mul_of_mem E
    ⟨hg.1, congrArg NBarSharp.val hg.2⟩ ⟨hh.1, congrArg NBarSharp.val hh.2⟩

theorem kappaBar_one (Drib : IndistinguishableRibetDatum E.Hecke (dyadicEisensteinIdeal E) G.ρ
    (dyadicCycChar E) (dyadicTautChar E) dyadicDecompGroup v₀) :
    kappaBar E Drib 1 = 0 :=
  NBarSharp.ext <| Cor72CocycleDescentHelper.kappaBarVal_one E Drib

theorem kappaBar_inv_of_mem {Drib : IndistinguishableRibetDatum E.Hecke (dyadicEisensteinIdeal E) G.ρ
    (dyadicCycChar E) (dyadicTautChar E) dyadicDecompGroup v₀} {g : Gal(New.Ω/F)}
    (hg : AlgEquiv.restrictNormalHom H g = 1 ∧ kappaBar E Drib g = 0) :
    kappaBar E Drib g⁻¹ = 0 :=
  NBarSharp.ext <| Cor72CocycleDescentHelper.kappaBarVal_inv_of_mem E
    ⟨hg.1, congrArg NBarSharp.val hg.2⟩

/-- The kernel `U := ker(res_H) ∩ ker(κ̄) ≤ Gal(Ω/F)`. -/
def kerKappaBar (Drib : IndistinguishableRibetDatum E.Hecke (dyadicEisensteinIdeal E) G.ρ
    (dyadicCycChar E) (dyadicTautChar E) dyadicDecompGroup v₀) : Subgroup Gal(New.Ω/F) where
  carrier := { g : Gal(New.Ω/F) | AlgEquiv.restrictNormalHom H g = 1 ∧ kappaBar E Drib g = 0 }
  mul_mem' {g h} hg hh := ⟨by rw [map_mul, hg.1, hh.1, mul_one], kappaBar_mul_of_mem E hg hh⟩
  one_mem' := ⟨map_one _, kappaBar_one E Drib⟩
  inv_mem' {g} hg := ⟨by rw [map_inv, hg.1, inv_one], kappaBar_inv_of_mem E hg⟩

private def nBarEquivSharp (Drib : IndistinguishableRibetDatum E.Hecke (dyadicEisensteinIdeal E) G.ρ
    (dyadicCycChar E) (dyadicTautChar E) dyadicDecompGroup v₀) :
    NBar E Drib ≃+ NBarSharp E Drib where
  toFun := NBarSharp.mk
  invFun := NBarSharp.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private lemma nBarEquivSharp_smul {Drib : IndistinguishableRibetDatum E.Hecke (dyadicEisensteinIdeal E) G.ρ
    (dyadicCycChar E) (dyadicTautChar E) dyadicDecompGroup v₀}
    (r : dyadicHiRingOver F H E.O₀ D.τ) (x : NBar E Drib) :
    r • nBarEquivSharp E Drib x = nBarEquivSharp E Drib
      ((algebraMap (dyadicHiRingOver F H E.O₀ D.τ) E.Hecke
        (dyadicHiRingInvolution F H E.O₀ D.τ r)) • x) :=
  rfl

end ModIReduction

section DescentTheorems

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]
  {D : DyadicData F H} {Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)}

/-- Some `2`-power lies in `I = ker E.φ` (since `E.x` is a non-zerodivisor in `R_hi(E.O₀)`). -/
theorem exists_two_pow_mem_dyadicEisensteinIdeal (E : DyadicCongruenceDatum F H D Θ_sharp) :
    ∃ m : ℕ, (2 : E.Hecke) ^ m ∈ dyadicEisensteinIdeal E :=
  Cor72CocycleDescentHelper.exists_two_pow_mem_dyadicEisensteinIdeal E

/-- `N̄^#` is a finite `2`-group (`BS2` L531). -/
theorem finite_NBarSharp (E : DyadicCongruenceDatum F H D Θ_sharp)
    [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω]
    {G : DyadicGaloisRepDatum E} {v₀ : DyadicPlaceIdx D}
    (Drib : IndistinguishableRibetDatum E.Hecke (dyadicEisensteinIdeal E) G.ρ
      (dyadicCycChar E) (dyadicTautChar E) dyadicDecompGroup v₀) :
    Finite (NBarSharp E Drib) := by
  have := Cor72CocycleDescentHelper.finite_NBar E Drib
  exact Finite.of_injective NBarSharp.val (fun _ _ h ↦ NBarSharp.ext h)

/-- `kerKappaBar` is an open normal subgroup of `Gal(Ω/F)` (via `G.continuous` + Artin–Rees). -/
theorem isOpen_and_normal_kerKappaBar (E : DyadicCongruenceDatum F H D Θ_sharp)
    [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω]
    {G : DyadicGaloisRepDatum E} {v₀ : DyadicPlaceIdx D}
    (Drib : IndistinguishableRibetDatum E.Hecke (dyadicEisensteinIdeal E) G.ρ
      (dyadicCycChar E) (dyadicTautChar E) dyadicDecompGroup v₀) :
    IsOpen (kerKappaBar E Drib : Set Gal(New.Ω/F)) ∧ (kerKappaBar E Drib).Normal := by
  have heq : kerKappaBar E Drib = Cor72CocycleDescentHelper.kerKappaBarAux E Drib :=
    Subgroup.ext fun g ↦ by
      simp [kerKappaBar, Cor72CocycleDescentHelper.kerKappaBarAux, kappaBar,
        Cor72CocycleDescentHelper.kappaBarVal, NBarSharp.ext_iff]
      intro _
      exact Submodule.Quotient.mk_eq_zero _
  rw [heq]
  exact Cor72CocycleDescentHelper.isOpen_and_normal_kerKappaBarAux E Drib

/-- **BS2 Cor. 7.2 (`L531–532`)**: applying `RW.cocycleHom` to `κ̄` on `L = fixedFieldOf kerKappaBar`
yields a surjective `R`-linear map `R ⊗_{ℤ[G]} ∇ ↠ N̄^#`. -/
theorem exists_surj_nabla_to_NBarSharp (E : DyadicCongruenceDatum F H D Θ_sharp)
    [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω]
    {G : DyadicGaloisRepDatum E} {v₀ : DyadicPlaceIdx D}
    (RW : RitterWeissDatum₂ F H D.S D.T)
    (Drib : IndistinguishableRibetDatum E.Hecke (dyadicEisensteinIdeal E) G.ρ
      (dyadicCycChar E) (dyadicTautChar E) dyadicDecompGroup v₀) :
    ∃ f : dyadicHiRingOver F H E.O₀ D.τ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] RW.Nabla →ₗ[
        dyadicHiRingOver F H E.O₀ D.τ] NBarSharp E Drib,
      Function.Surjective f :=
  Cor72CocycleDescentHelper.exists_surj_nabla_to_M E RW Drib (NBarSharp E Drib)
    (nBarEquivSharp E Drib) (nBarEquivSharp_smul E)

/-- Fitting inclusion over `R_hi(E.O₀)` from `Drib.fitting_le` and `R ⊗ ∇ ↠ N̄^#` (`BS2` L532). -/
theorem fitting_nabla_over_O₀_le (E : DyadicCongruenceDatum F H D Θ_sharp)
    [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω]
    {G : DyadicGaloisRepDatum E} {v₀ : DyadicPlaceIdx D}
    (RW : RitterWeissDatum₂ F H D.S D.T)
    (Drib : IndistinguishableRibetDatum E.Hecke (dyadicEisensteinIdeal E) G.ρ
      (dyadicCycChar E) (dyadicTautChar E) dyadicDecompGroup v₀)
    (f : dyadicHiRingOver F H E.O₀ D.τ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] RW.Nabla →ₗ[
        dyadicHiRingOver F H E.O₀ D.τ] NBarSharp E Drib)
    (hf : Function.Surjective f) :
    ∀ y : dyadicHiRingOver F H E.O₀ D.τ,
      MemFittingIdealZero (dyadicHiRingOver F H E.O₀ D.τ)
        (dyadicHiRingOver F H E.O₀ D.τ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] RW.Nabla) y →
      dyadicHiRingInvolution F H E.O₀ D.τ y ∈ Ideal.span {E.x} :=
  Cor72CocycleDescentHelper.fitting_nabla_over_O₀_le_of_equiv E RW Drib (NBarSharp E Drib)
    (nBarEquivSharp E Drib) (nBarEquivSharp_smul E) f hf

end DescentTheorems

end Lib.BrumerStark.DyadicRibet
