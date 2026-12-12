module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesBdry
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesMorphBase
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTarget
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import Mathlib.Tactic.Lemma
import TauCeti.CategoryTheory.Thin
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Local Boundary Morphism `φ_loc_inf_hom` and `φ_loc_base` (`g = 1`)

Constructs `φ_loc_inf_hom`, `φ_loc_base : ℰ₀ B W ⟶ 𝒬_loc C hcop_pe`, `φ_loc_inf_hom_app_top`,
and `φ_loc_base_app_top`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits CongruenceSubgroup Complex Filter IsLocalRing
  Matrix.SpecialLinearGroup MonoidalCategory MulOpposite Opposite Subgroup.CompactifiedQuotient
  TauCeti TauCeti.AlgebraicGeometry TauCeti.InvariantQuotient TauCeti.ModularForm
  TauCeti.RiemannSurface TopologicalSpace UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped Classical Matrix MatrixGroups ModularForm nonZeroDivisors Real

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section MorphLocDef

attribute [local instance] trivMulActionFinTwo

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

def toModHomLoc {A : CommRingCat} {X Y : ModuleCat A} (f : X →ₗ[A] Y) : X ⟶ Y := ModuleCat.ofHom f

def φ_loc_inf_hom {pe w : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (hw_odd : Odd w) (hw13 : 13 ≤ w)
    (W : BaseCuspWeightForm B pe w) :
    (Scheme.Modules.restrictFunctor (j_inf B pe)).obj (ℰ₀ B W) ⟶
      (Scheme.Modules.pushforward (i_inf C hcop_pe)).obj (M_bdry B pe) :=
  let R := CommRingCat.of (A_inf_inv B pe); let N₁ := (Scheme.Modules.restrictFunctor (j_inf B pe)).obj (ℰ₀ B W)
  let N₂ := (Scheme.Modules.pushforward (i_inf C hcop_pe)).obj (M_bdry B pe); have _ : N₁.IsQuasicoherent := inferInstance
  let M₁ := moduleSpecΓFunctor.obj N₁; let M₂ := moduleSpecΓFunctor.obj N₂
  let e_top := tilde.toOpen (R := CommRingCat.of (bdryRing B pe)) (ModuleCat.of (bdryRing B pe) (bdryMod B pe)) ⊤
  let f_add : Γ(N₁, ⊤) →+ Γ(N₂, ⊤) :=
    { toFun := fun u ↦ e_top.hom (fun z ↦ cuspConstTermHom C hcop_pe hpe hw_odd hw13 W z (secToInf W u))
      map_zero' := by
        let hmN := dvd_mul_left m pe; let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
        have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1; have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
        have hz : (fun z ↦ cuspConstTermHom C hcop_pe hpe hw_odd hw13 W z (secToInf W 0)) = (0 : bdryMod B pe) :=
          bdryMod_ext fun z ↦ by rw [show secToInf W 0 = 0 from (secToInf W).map_zero, (cuspConstTermHom C hcop_pe hpe hw_odd hw13 W z).map_zero]; rfl
        change e_top.hom _ = 0; rw [hz]; exact map_zero e_top.hom
      map_add' := fun u v ↦ by
        let hmN := dvd_mul_left m pe; let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
        have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1; have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
        let φu : bdryMod B pe := fun z ↦ cuspConstTermHom C hcop_pe hpe hw_odd hw13 W z (secToInf W u)
        let φv : bdryMod B pe := fun z ↦ cuspConstTermHom C hcop_pe hpe hw_odd hw13 W z (secToInf W v)
        let φuv : bdryMod B pe := fun z ↦ cuspConstTermHom C hcop_pe hpe hw_odd hw13 W z (secToInf W (u + v))
        have hfun : φuv = φu + φv := bdryMod_ext fun z ↦ by
          dsimp only [φuv, φu, φv]
          rw [(secToInf W).map_add u v, (cuspConstTermHom C hcop_pe hpe hw_odd hw13 W z).map_add]; rfl
        change e_top.hom φuv = e_top.hom φu + e_top.hom φv
        rw [hfun, e_top.hom.map_add] }
  let g_add : M₁ →+ M₂ := N₂.moduleSpecΓAddEquiv.symm.toAddMonoidHom.comp
    (f_add.comp N₁.moduleSpecΓAddEquiv.toAddMonoidHom)
  let g_lin : M₁ ⟶ M₂ := toModHomLoc
    { g_add with
      map_smul' := fun (r : A_inf_inv B pe) (u : M₁) ↦ by
        rw [RingHom.id_apply]
        change N₂.moduleSpecΓAddEquiv.symm (f_add (N₁.moduleSpecΓAddEquiv (r • u))) =
          r • N₂.moduleSpecΓAddEquiv.symm (f_add (N₁.moduleSpecΓAddEquiv u))
        rw [N₁.moduleSpecΓAddEquiv_smul, ← N₂.moduleSpecΓAddEquiv_symm_smul]
        refine congrArg N₂.moduleSpecΓAddEquiv.symm ?_
        let u₀ := N₁.moduleSpecΓAddEquiv u
        let φu : bdryMod B pe := fun z ↦ cuspConstTermHom C hcop_pe hpe hw_odd hw13 W z (secToInf W u₀)
        let φru : bdryMod B pe := fun z ↦ cuspConstTermHom C hcop_pe hpe hw_odd hw13 W z (secToInf W ((Scheme.ΓSpecIso R).inv r • u₀))
        have hfun : φru = evBdry C hcop_pe r • φu := bdryMod_ext fun z ↦ by
          let hmN := dvd_mul_left m pe; let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
          have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1; have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
          dsimp only [φru]; rw [cuspConstTermHom_smul_aInf C hcop_pe hpe hw_odd hw13 W z (secToInf W u₀)
            (secToInf W ((Scheme.ΓSpecIso R).inv r • u₀)) (infInvToAInf B pe r) (secToInf_smul W r u₀)]
          change _ = (evBdry C hcop_pe r • φu) z; rw [bdryMod_smul_apply, evBdry_cuspOrbitProj C hcop_pe hpe z r]; rfl
        have hi : (Scheme.ΓSpecIso (.of (bdryRing B pe))).inv (evBdry C hcop_pe r) =
            (i_inf C hcop_pe).appTop ((Scheme.ΓSpecIso R).inv r) := by
          rw [i_inf, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]; rfl
        let y₀ : Γ(M_bdry B pe, ⊤) := e_top.hom φu
        have htop_eq : (e_top.hom φru : Γ(M_bdry B pe, ⊤)) =
            (i_inf C hcop_pe).appTop ((Scheme.ΓSpecIso R).inv r) • y₀ := by
          rw [hfun, e_top.hom.map_smul, ← hi]
          exact (Scheme.Modules.smul_Spec_def (M := M_bdry B pe) (U := ⊤)
            (evBdry C hcop_pe r : CommRingCat.of (bdryRing B pe)) y₀).trans (by
            rw [Functor.map_apply_eq_self])
        exact htop_eq }
  (Scheme.Modules.moduleSpecΓFunctor_map_bijective N₁ N₂).2 g_lin |>.choose

def φ_loc_base {pe w : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (hw_odd : Odd w) (hw13 : 13 ≤ w)
    (W : BaseCuspWeightForm B pe w) :
    ℰ₀ B W ⟶ 𝒬_loc C hcop_pe :=
  ((Scheme.Modules.restrictAdjunction (j_inf B pe)).homEquiv (ℰ₀ B W)
      ((Scheme.Modules.pushforward (i_inf C hcop_pe)).obj (M_bdry B pe)))
    (φ_loc_inf_hom C hcop_pe hpe hw_odd hw13 W) ≫
    (Scheme.Modules.pushforwardComp (i_inf C hcop_pe) (j_inf B pe)).hom.app (M_bdry B pe) ≫
    (Scheme.Modules.pushforwardCongr (i_inf_comp_j_inf C hcop_pe)).hom.app (M_bdry B pe)

lemma φ_loc_inf_hom_app_top {pe w : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (hw_odd : Odd w) (hw13 : 13 ≤ w)
    (W : BaseCuspWeightForm B pe w)
    (x : Γ((Scheme.Modules.restrictFunctor (j_inf B pe)).obj (ℰ₀ B W), ⊤)) :
    (φ_loc_inf_hom C hcop_pe hpe hw_odd hw13 W).app ⊤ x =
      (tilde.toOpen (R := CommRingCat.of (bdryRing B pe))
        (ModuleCat.of (bdryRing B pe) (bdryMod B pe)) ⊤).hom
        ((fun z ↦ cuspConstTermHom C hcop_pe hpe hw_odd hw13 W z (secToInf W x) : bdryMod B pe)) := by
  let ψ := φ_loc_inf_hom C hcop_pe hpe hw_odd hw13 W
  let N₁ := (Scheme.Modules.restrictFunctor (j_inf B pe)).obj (ℰ₀ B W)
  let N₂ := (Scheme.Modules.pushforward (i_inf C hcop_pe)).obj (M_bdry B pe)
  have hψ : moduleSpecΓFunctor.map ψ = _ :=
    (Scheme.Modules.moduleSpecΓFunctor_map_bijective _ _).2 _ |>.choose_spec
  exact N₂.moduleSpecΓAddEquiv.symm.injective <|
    (Scheme.Modules.Hom.moduleSpecΓAddEquiv_symm_naturality ψ x).trans <|
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hψ) (N₁.moduleSpecΓAddEquiv.symm x)).trans <|
        congrArg (fun y ↦ N₂.moduleSpecΓAddEquiv.symm
            ((tilde.toOpen (R := CommRingCat.of (bdryRing B pe))
              (ModuleCat.of (bdryRing B pe) (bdryMod B pe)) ⊤).hom
              ((fun z ↦ cuspConstTermHom C hcop_pe hpe hw_odd hw13 W z (secToInf W y) : bdryMod B pe))))
          (N₁.moduleSpecΓAddEquiv.apply_symm_apply x)

lemma φ_loc_base_app_top {pe w : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (hw_odd : Odd w) (hw13 : 13 ≤ w)
    (W : BaseCuspWeightForm B pe w) (s : Γ(ℰ₀ B W, ⊤)) :
    (φ_loc_base C hcop_pe hpe hw_odd hw13 W).app ⊤ s =
      (tilde.toOpen (R := CommRingCat.of (bdryRing B pe))
        (ModuleCat.of (bdryRing B pe) (bdryMod B pe)) ⊤).hom
        ((fun z ↦ cuspConstTermHom C hcop_pe hpe hw_odd hw13 W z
          ⟨(ℰ₀_globalEquiv B W s).1, (ℰ₀_globalEquiv B W s).2.2⟩ : bdryMod B pe)) := by
  let ψ := φ_loc_inf_hom C hcop_pe hpe hw_odd hw13 W
  let x_u : Γ((Scheme.Modules.restrictFunctor (j_inf B pe)).obj (ℰ₀ B W), ⊤) :=
    ((Scheme.Modules.restrictAdjunction (j_inf B pe)).unit.app (ℰ₀ B W)).app ⊤ s
  dsimp only [φ_loc_base]; delta 𝒬_loc at *
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, Adjunction.homEquiv_unit, Scheme.Modules.pushforwardCongr_hom_app_app,
    Scheme.Modules.pushforwardComp_hom_app_app]
  have hpre_top : (M_bdry B pe).presheaf.map (eqToHom (by
        rw [← i_inf_comp_j_inf C hcop_pe, Scheme.Hom.comp_preimage] :
        iBdry C hcop_pe ⁻¹ᵁ ⊤ = i_inf C hcop_pe ⁻¹ᵁ (j_inf B pe ⁻¹ᵁ ⊤))).op (ψ.app ⊤ x_u) =
      ψ.app ⊤ x_u := by erw [Functor.map_apply_eq_self]
  change (M_bdry B pe).presheaf.map (eqToHom _).op (ψ.app ⊤ x_u) = _
  erw [hpre_top]
  rw [φ_loc_inf_hom_app_top]
  exact congrArg (tilde.toOpen (R := CommRingCat.of (bdryRing B pe))
      (ModuleCat.of (bdryRing B pe) (bdryMod B pe)) ⊤).hom (bdryMod_ext fun z ↦
      congrArg (cuspConstTermHom C hcop_pe hpe hw_odd hw13 W z) (Subtype.ext (secToInf_restrict_global W s)))

end MorphLocDef

end Lib.HilbertModularForms.Silliman.DegreeOne
