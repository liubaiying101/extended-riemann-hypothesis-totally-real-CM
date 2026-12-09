module

public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.FormalCuspChartTransfer
import Lib.HilbertModularForms.Geometry.Engine.AnalyticallyNormalOfGRing
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.AdicCompletionUnique
import Lib.HilbertModularForms.Geometry.Engine.RMAugMinCompactCuspChartProps
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Downward `FormalCuspChartData` Descent (`ChartDescent`)

`FormalCuspChartData.descend`: given a chart `D_Y` on `Y`, a morphism `π : Y ⟶ X` over `Spec O`
into a normal integral locally Noetherian G-ring scheme `X`, an injective transition
`ι : T_X →+* D_Y.T`, and a local stalk hom `ψ_X : 𝒪_{X, π c_Y} →+* T_X` with
`ι ∘ ψ_X = D_Y.ψ ∘ π^♯`, produces a chart on `X` at `π D_Y.c`, provided the stalk extension
`𝒪_{Y, c_Y} ⧸ 𝔪_X 𝒪_{Y, c_Y}` is finite over `𝒪_{X, π c_Y}` (`hint` via
`isIntegral_adicCompletion_of_finite_quotient`) and `dim 𝒪_{X, π c_Y} ≤ dim T_X` (`hinj`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.Excellence
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section ChartDescent

/-- A ring hom `ψX` whose composite with any `ι` is a composite of local homs is local. -/
lemma isLocalHom_of_comp_eq {R S T T' : Type*} [CommRing R] [CommRing S] [CommRing T]
    [CommRing T'] (f : R →+* S) [IsLocalHom f] (ψ : S →+* T') [IsLocalHom ψ] (ψX : R →+* T)
    (ι : T →+* T') (h : ι.comp ψX = ψ.comp f) : IsLocalHom ψX :=
  ⟨fun r hr ↦ by
    have h1 : IsUnit (ψ (f r)) := by
      rw [← RingHom.comp_apply, ← h, RingHom.comp_apply]; exact hr.map ι
    exact isUnit_of_map_unit f r (isUnit_of_map_unit ψ _ h1)⟩

/-- Integrality descends along an injective `ι`. -/
lemma isIntegral_of_comp_injective {A T T' : Type*} [CommRing A] [CommRing T] [CommRing T']
    (g : A →+* T) (ι : T →+* T') (hι : Function.Injective ι) (h : (ι.comp g).IsIntegral) :
    g.IsIntegral := by
  intro t
  obtain ⟨p, hp_mon, hp_eval⟩ := h (ι t)
  refine ⟨p, hp_mon, hι ?_⟩
  rw [map_zero, Polynomial.hom_eval₂]
  exact hp_eval

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O]

/-- Base compatibility of `ψ_X` at the global constants. -/
lemma descend_hϖ {X Y : Scheme.{0}} {toXBase : X ⟶ Spec (.of O)} {toYBase : Y ⟶ Spec (.of O)}
    (D_Y : FormalCuspChartData (F := F) O toYBase) (π : Y ⟶ X) (hπ_over : π ≫ toXBase = toYBase)
    {L' : Submodule ℤ F} {M_hi' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL' : L' ≤ ((M_hi' : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U' : Subgroup (𝓞 F)ˣ} {hU' : U' ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL' : ∀ u ∈ U', ∀ ν ∈ L', ((u : (𝓞 F)ˣ) : F) * ν ∈ L'}
    (ι : FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O →+* D_Y.T) (hι_inj : Function.Injective ι)
    (hι_const : ∀ o : O, ι (FormalRingQ0Lat.constHom O o) = FormalRingQ0Lat.constHom O o)
    (ψ_X : X.presheaf.stalk (π D_Y.c) →+* FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O)
    (hψ_comp : ι.comp ψ_X = D_Y.ψ.comp (π.stalkMap D_Y.c).hom) (o : O) :
    ψ_X (X.presheaf.germ ⊤ (π D_Y.c) trivial (toXBase.appTop ((Scheme.ΓSpecIso (.of O)).inv o))) =
      FormalRingQ0Lat.constHom O o := by
  apply hι_inj
  rw [hι_const, ← RingHom.comp_apply, hψ_comp, RingHom.comp_apply]
  have h2 := Scheme.Hom.germ_stalkMap_apply π ⊤ D_Y.c trivial
    (toXBase.appTop ((Scheme.ΓSpecIso (.of O)).inv o))
  erw [h2]
  have h1 : π.app ⊤ (toXBase.appTop ((Scheme.ΓSpecIso (.of O)).inv o)) =
      toYBase.appTop ((Scheme.ΓSpecIso (.of O)).inv o) := by
    subst hπ_over; rfl
  erw [h1]
  exact D_Y.hϖ_compat o

omit [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] in
/-- Germ of `openBaseRingHom` at any point equals the germ of the global constant. -/
lemma germ_openBaseRingHom {X : Scheme.{0}} (toXBase : X ⟶ Spec (.of O)) {W : X.Opens}
    {x : X} (hx : x ∈ W) (o : O) :
    X.presheaf.germ W x hx (openBaseRingHom toXBase W o) =
      X.presheaf.germ ⊤ x trivial (toXBase.appTop ((Scheme.ΓSpecIso (.of O)).inv o)) := by
  rw [← X.presheaf.germ_res (homOfLE le_top) x hx]
  rfl

/-- Completion integrality `hint` for the descended stalk hom `ψ_X`. -/
lemma descend_hint {X Y : Scheme.{0}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    {toYBase : Y ⟶ Spec (.of O)} (D_Y : FormalCuspChartData (F := F) O toYBase) (π : Y ⟶ X)
    {L' : Submodule ℤ F} {M_hi' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL' : L' ≤ ((M_hi' : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U' : Subgroup (𝓞 F)ˣ} {hU' : U' ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL' : ∀ u ∈ U', ∀ ν ∈ L', ((u : (𝓞 F)ˣ) : F) * ν ∈ L'}
    (ι : FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O →+* D_Y.T) (hι_inj : Function.Injective ι)
    (ψ_X : X.presheaf.stalk (π D_Y.c) →+* FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O)
    [IsLocalHom ψ_X] (hψ_comp : ι.comp ψ_X = D_Y.ψ.comp (π.stalkMap D_Y.c).hom)
    (hfinq : letI : Algebra (X.presheaf.stalk (π D_Y.c)) (Y.presheaf.stalk D_Y.c) :=
        (π.stalkMap D_Y.c).hom.toAlgebra
      Module.Finite (X.presheaf.stalk (π D_Y.c))
        (Y.presheaf.stalk D_Y.c ⧸
          (maximalIdeal (X.presheaf.stalk (π D_Y.c))).map (π.stalkMap D_Y.c).hom)) :
    (formalRingQ0LatAdicLiftHom ψ_X).IsIntegral := by
  let _ : IsLocalRing D_Y.T := isLocalRing_formalRingQ0Lat
  let f_st := (π.stalkMap D_Y.c).hom
  have hle_st : (maximalIdeal (X.presheaf.stalk (π D_Y.c))).map f_st ≤
      maximalIdeal (Y.presheaf.stalk D_Y.c) :=
    Ideal.map_le_iff_le_comap.mpr fun x hx ↦
      (mem_maximalIdeal _).mpr fun hu ↦ (mem_maximalIdeal _).mp hx (isUnit_of_map_unit f_st x hu)
  let f_hat := adicCompletionLiftQuotHom (maximalIdeal (X.presheaf.stalk (π D_Y.c)))
    (maximalIdeal (Y.presheaf.stalk D_Y.c)) f_st hle_st
  have hf_val (r : X.presheaf.stalk (π D_Y.c)) :
      f_hat (AdicCompletion.of _ _ r) = AdicCompletion.of _ _ (f_st r) :=
    AdicCompletion.ext fun k ↦ adicCompletionLiftQuotHom_val _ _ f_st hle_st _ k r rfl
  have hmax (m) (hm : m ∈ maximalIdeal (X.presheaf.stalk (π D_Y.c))) :
      D_Y.ψ (f_st m) ∈ maximalIdeal D_Y.T :=
    (mem_maximalIdeal _).mpr fun hu ↦
      (mem_maximalIdeal _).mp (hle_st (Ideal.mem_map_of_mem _ hm)) (isUnit_of_map_unit D_Y.ψ _ hu)
  have hcomp_hat : (formalRingQ0LatAdicLiftHom D_Y.ψ).comp f_hat =
      ι.comp (formalRingQ0LatAdicLiftHom ψ_X) := by
    refine adicCompletion_hom_eq_of_of_eq _ _ (fun m hm ↦ ?_) (fun m hm ↦ ?_) fun r ↦ ?_
    · rw [RingHom.comp_apply, hf_val, formalRingQ0LatAdicLiftHom_of]; exact hmax m hm
    · rw [RingHom.comp_apply, formalRingQ0LatAdicLiftHom_of, ← RingHom.comp_apply, hψ_comp,
        RingHom.comp_apply]; exact hmax m hm
    · rw [RingHom.comp_apply, RingHom.comp_apply, hf_val, formalRingQ0LatAdicLiftHom_of,
        formalRingQ0LatAdicLiftHom_of]
      exact (RingHom.congr_fun hψ_comp r).symm
  refine isIntegral_of_comp_injective _ ι hι_inj ?_
  rw [← hcomp_hat]
  exact RingHom.IsIntegral.trans _ _
    (isIntegral_adicCompletion_of_finite_quotient f_st hle_st hfinq) D_Y.hint

/-- **Downward chart descent** along `π : Y ⟶ X` (see module docstring). -/
def FormalCuspChartData.descend {X Y : Scheme.{0}} [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] [AlgebraicGeometry.IsIntegral X]
    {toXBase : X ⟶ Spec (.of O)} {toYBase : Y ⟶ Spec (.of O)}
    (D_Y : FormalCuspChartData (F := F) O toYBase)
    (hnorm_X : IsNormalScheme X) (hGR_X : ∀ x : X, IsGRing (X.presheaf.stalk x))
    (π : Y ⟶ X) (hπ_over : π ≫ toXBase = toYBase)
    (W_X : X.Opens) (hW_X : IsAffineOpen W_X) (hcW : π D_Y.c ∈ W_X)
    {L' : Submodule ℤ F} {M_hi' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL' : L' ≤ ((M_hi' : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U' : Subgroup (𝓞 F)ˣ} {hU' : U' ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL' : ∀ u ∈ U', ∀ ν ∈ L', ((u : (𝓞 F)ˣ) : F) * ν ∈ L'}
    (ι : FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O →+* D_Y.T) (hι_inj : Function.Injective ι)
    (hι_const : ∀ o : O, ι (FormalRingQ0Lat.constHom O o) = FormalRingQ0Lat.constHom O o)
    (ψ_X : X.presheaf.stalk (π D_Y.c) →+* FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O)
    (hψ_inj : Function.Injective ψ_X)
    (hψ_comp : ι.comp ψ_X = D_Y.ψ.comp (π.stalkMap D_Y.c).hom)
    (hfinq : letI : Algebra (X.presheaf.stalk (π D_Y.c)) (Y.presheaf.stalk D_Y.c) :=
        (π.stalkMap D_Y.c).hom.toAlgebra
      Module.Finite (X.presheaf.stalk (π D_Y.c))
        (Y.presheaf.stalk D_Y.c ⧸
          (maximalIdeal (X.presheaf.stalk (π D_Y.c))).map (π.stalkMap D_Y.c).hom))
    (hdim_X : ringKrullDim (X.presheaf.stalk (π D_Y.c)) ≤
      ringKrullDim (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O)) :
    FormalCuspChartData (F := F) O toXBase :=
  letI : IsLocalHom ψ_X := isLocalHom_of_comp_eq (π.stalkMap D_Y.c).hom D_Y.ψ ψ_X ι hψ_comp
  { L := L', M_hi := M_hi', hL := hL', U := U', hU := hU', hUL := hUL'
    W := W_X
    hW := hW_X
    φ := ψ_X.comp (X.presheaf.germ W_X (π D_Y.c) hcW).hom
    hφ_inj := hψ_inj.comp (germ_injective_of_isIntegral X (π D_Y.c) hcW)
    hφ_base := fun o ↦ by
      rw [RingHom.comp_apply]
      change ψ_X (X.presheaf.germ W_X (π D_Y.c) hcW (openBaseRingHom toXBase W_X o)) = _
      rw [germ_openBaseRingHom toXBase hcW o]
      exact descend_hϖ D_Y π hπ_over ι hι_inj hι_const ψ_X hψ_comp o
    c := π D_Y.c
    hc_mem := hcW
    ψ := ψ_X
    hψ_inj := hψ_inj
    hψ_germ := fun _ ↦ rfl
    hϖ_compat := descend_hϖ D_Y π hπ_over ι hι_inj hι_const ψ_X hψ_comp
    hint := descend_hint D_Y π ι hι_inj ψ_X hψ_comp hfinq
    hinj := by
      have _ : IsNoetherianRing (X.presheaf.stalk (π D_Y.c)) := inferInstance
      have _ : IsGRing (X.presheaf.stalk (π D_Y.c)) := hGR_X (π D_Y.c)
      have _ : IsDomain (X.presheaf.stalk (π D_Y.c)) :=
        (isNormalScheme_iff_forall_stalk.mp hnorm_X (π D_Y.c)).1
      have _ : IsIntegrallyClosed (X.presheaf.stalk (π D_Y.c)) :=
        (isNormalScheme_iff_forall_stalk.mp hnorm_X (π D_Y.c)).2
      have _ : IsDomain (AdicCompletion (maximalIdeal (X.presheaf.stalk (π D_Y.c)))
          (X.presheaf.stalk (π D_Y.c))) :=
        (isDomain_and_isIntegrallyClosed_adicCompletion_of_isGRing
          (R := X.presheaf.stalk (π D_Y.c))).1
      exact injective_adicLift_of_isIntegral_of_krullDim_le ψ_X
        (descend_hint D_Y π ι hι_inj ψ_X hψ_comp hfinq) hdim_X }

end ChartDescent

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
