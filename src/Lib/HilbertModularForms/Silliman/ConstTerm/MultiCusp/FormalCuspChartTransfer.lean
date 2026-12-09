module

public import Lib.HilbertModularForms.Geometry.Engine.AnalyticallyNormalOfGRing
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.AdicCompletionUnique
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.AffinePullbackChart
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.BaseChangeCuspPoint
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.FiniteCoverCuspLift
public import Lib.HilbertModularForms.Geometry.Engine.RMAugMinCompactCuspChartProps
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TypeStar

/-!
# Abstract `FormalCuspChartData` and Finite-Cover Cusp-Chart Transfer

1. `ringKrullDim_le_of_isIntegral_injective` & `ringKrullDim_stalk_le_of_finite`:
   Krull-dimension bounds for injective integral ring homs and finite scheme morphisms.
2. `FormalCuspChartData O toBase`:
   abstract `FormalRingQ0Lat` cusp chart with `hint` and `hinj`, canonical `O`-section
   `D.section_ : Spec O ⟶ Y` (`D.section_over`, `D.section_closedPoint`).
3. `FormalCuspChartData.ofFiniteCover`:
   transfers a `FormalCuspChartData` (including both `hint` and `hinj`, and preserving the
   Krull-dimension bound `ringKrullDim 𝒪_{Y, c_Y} ≤ ringKrullDim T'`) along any finite morphism
   `toZ : Y ⟶ Z` from an integral, normal, locally Noetherian G-ring `O`-scheme `Y`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField Order
  TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp

section KrullDimTransfer

/-- An injective integral ring homomorphism cannot decrease Krull dimension (Going-Up). -/
theorem ringKrullDim_le_of_isIntegral_injective {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf_inj : Function.Injective f) (hf_int : f.IsIntegral) :
    ringKrullDim A ≤ ringKrullDim B := by
  let _ : Algebra A B := f.toAlgebra; have _ : Algebra.IsIntegral A B := ⟨hf_int⟩
  have hker : (⊥ : Ideal B).under A = ⊥ := by
    rw [Ideal.under_def, ← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot f).mp hf_inj
  have hlift : ∀ (n : ℕ) (p : Fin (n + 1) → PrimeSpectrum A), StrictMono p →
      ∃ q : Fin (n + 1) → PrimeSpectrum B,
        StrictMono q ∧ ∀ i, (q i).asIdeal.under A = (p i).asIdeal := by
    intro n; induction n with
    | zero =>
      intro p _
      obtain ⟨Q, -, hQp, hQu⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral (R := A) (S := B) (p 0).asIdeal ⊥ (hker ▸ bot_le)
      exact ⟨fun _ ↦ ⟨Q, hQp⟩, fun i j hij ↦ by omega, fun i ↦ by fin_cases i; exact hQu⟩
    | succ n ih =>
      intro p hp
      obtain ⟨q₀, hq₀_mono, hq₀_u⟩ :=
        ih (fun i ↦ p i.castSucc) (fun i j hij ↦ hp (Fin.castSucc_lt_castSucc_iff.mpr hij))
      have hle : (q₀ (Fin.last n)).asIdeal.under A ≤ (p (Fin.last (n + 1))).asIdeal := by
        rw [hq₀_u (Fin.last n)]; exact (hp (Fin.castSucc_lt_last (Fin.last n))).le
      obtain ⟨Q, hQ_ge, hQp, hQu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (R := A) (S := B)
        (p (Fin.last (n + 1))).asIdeal (q₀ (Fin.last n)).asIdeal hle
      let q : Fin (n + 2) → PrimeSpectrum B := Fin.snoc q₀ ⟨Q, hQp⟩
      refine ⟨q, Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_,
        Fin.lastCases (by simpa [q] using hQu) (fun j ↦ by simpa [q] using hq₀_u j)⟩
      by_cases hi : i.1 < n
      · let i' : Fin n := ⟨i.1, hi⟩
        rw [show i.castSucc = i'.castSucc.castSucc from Fin.ext rfl,
          show i.succ = i'.succ.castSucc from Fin.ext rfl]
        simp only [q, Fin.snoc_castSucc]; exact hq₀_mono Fin.castSucc_lt_succ
      · have hi_eq : i = Fin.last n := Fin.ext (by dsimp [Fin.last]; omega)
        subst hi_eq; simp only [q, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
        refine lt_of_le_of_ne hQ_ge fun heq ↦ ?_
        have hu := congrArg (fun x : PrimeSpectrum B ↦ x.asIdeal.under A) heq
        dsimp only at hu; rw [hq₀_u (Fin.last n), hQu] at hu
        exact (hp (Fin.castSucc_lt_last (Fin.last n))).ne (PrimeSpectrum.ext hu)
  refine iSup_le fun s ↦ ?_
  obtain ⟨q, hq_mono, -⟩ := hlift s.length s.toFun s.strictMono
  exact le_iSup_of_le ⟨s.length, q, fun _ ↦ hq_mono Fin.castSucc_lt_succ⟩ le_rfl

/-- For a finite morphism `toZ : Y ⟶ Z` and an affine open `W_Z ⊆ Z`, every `y ∈ toZ ⁻¹ᵁ W_Z`
satisfies `ringKrullDim 𝒪_{Y, y} ≤ ringKrullDim 𝒪_{Z, toZ y}` (integral incomparability). -/
theorem ringKrullDim_stalk_le_of_finite {Y Z : Scheme.{0}} (toZ : Y ⟶ Z) [IsFinite toZ]
    {W_Z : Z.Opens} (hW_Z : IsAffineOpen W_Z) {y : Y} (hy : y ∈ toZ ⁻¹ᵁ W_Z) :
    ringKrullDim (Y.presheaf.stalk y) ≤ ringKrullDim (Z.presheaf.stalk (toZ y)) := by
  let W_Y := toZ ⁻¹ᵁ W_Z; have hW_Y : IsAffineOpen W_Y := hW_Z.preimage toZ
  let f : Γ(Z, W_Z) →+* Γ(Y, W_Y) := (toZ.app W_Z).hom
  let _ : Algebra Γ(Z, W_Z) Γ(Y, W_Y) := f.toAlgebra
  have _ : Algebra.IsIntegral Γ(Z, W_Z) Γ(Y, W_Y) := ⟨(toZ.finite_app W_Z hW_Z).to_isIntegral⟩
  let g_Y : Γ(Y, W_Y) →+* Y.presheaf.stalk y := (Y.presheaf.germ W_Y y hy).hom
  let g_Z : Γ(Z, W_Z) →+* Z.presheaf.stalk (toZ y) := (Z.presheaf.germ W_Z (toZ y) hy).hom
  let f_st : Z.presheaf.stalk (toZ y) →+* Y.presheaf.stalk y := (toZ.stalkMap y).hom
  let _ : Algebra Γ(Y, W_Y) (Y.presheaf.stalk y) := g_Y.toAlgebra
  have _ : IsLocalization (hW_Y.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl (Y.presheaf.stalk y) :=
    hW_Y.isLocalization_stalk ⟨y, hy⟩
  have hcomm : g_Y.comp f = f_st.comp g_Z :=
    RingHom.ext fun b ↦ (Scheme.Hom.germ_stalkMap_apply toZ W_Z y hy b).symm
  refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap f_st) fun P₁ P₂ hlt ↦
    lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq ↦ ?_
  have hQ_lt : PrimeSpectrum.comap g_Y P₁ < PrimeSpectrum.comap g_Y P₂ :=
    lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun hQ ↦
      hlt.ne (PrimeSpectrum.localization_comap_injective (Y.presheaf.stalk y)
        (hW_Y.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl hQ)
  have hunder : (P₁.asIdeal.comap g_Y).under Γ(Z, W_Z) = (P₂.asIdeal.comap g_Y).under Γ(Z, W_Z) := by
    change (P₁.asIdeal.comap g_Y).comap f = (P₂.asIdeal.comap g_Y).comap f
    rw [Ideal.comap_comap, Ideal.comap_comap, hcomm, ← Ideal.comap_comap, ← Ideal.comap_comap]
    exact congrArg (fun Q : PrimeSpectrum (Z.presheaf.stalk (toZ y)) ↦ Q.asIdeal.comap g_Z) heq
  exact (Ideal.IsIntegral.under_lt_under hQ_lt).ne hunder

theorem mem_primeIdealOf_iff_not_isUnit_germ {X : Scheme.{0}} {W : X.Opens}
    (hW : IsAffineOpen W) {x : X} (hx : x ∈ W) (a : Γ(X, W)) :
    a ∈ (hW.primeIdealOf ⟨x, hx⟩).asIdeal ↔ ¬ IsUnit (X.presheaf.germ W x hx a) := by
  let _ : Algebra Γ(X, W) (X.presheaf.stalk x) := (X.presheaf.germ W x hx).hom.toAlgebra
  have _ : IsLocalization (hW.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (X.presheaf.stalk x) :=
    hW.isLocalization_stalk ⟨x, hx⟩
  refine ⟨fun ha hu ↦ notMem_maximalIdeal.mpr hu ?_, fun hnot ↦ by_contra fun ha ↦
    hnot (IsLocalization.map_units (X.presheaf.stalk x)
      (⟨a, ha⟩ : (hW.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl))⟩
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal
    (hW.primeIdealOf ⟨x, hx⟩).asIdeal (X.presheaf.stalk x)]
  exact Ideal.mem_map_of_mem _ ha

theorem stalk_eqToHom_germ {X : Scheme.{0}} {W : X.Opens} {x y : X} (h : x = y)
    (hx : x ∈ W) (b : Γ(X, W)) :
    (eqToHom (congrArg X.presheaf.stalk h)) (X.presheaf.germ W x hx b) =
      X.presheaf.germ W y (h ▸ hx) b := by
  subst h; rfl

theorem isLocalHom_stalk_eqToHom {X : Scheme.{0}} {x y : X} (h : x = y) :
    IsLocalHom (eqToHom (congrArg X.presheaf.stalk h)).hom := by
  subst h; exact ⟨fun _ hx ↦ hx⟩

end KrullDimTransfer

section FormalCuspChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Abstract `FormalRingQ0Lat` cusp chart on an `O`-scheme `Y ⟶ Spec O` (`O` a complete DVR),
bundling the affine chart `W`, injective chart hom `φ`, cusp point `c ∈ W`, local injective stalk
hom `ψ`, and BOTH completion integrality (`hint`) and completion injectivity (`hinj`). -/
structure FormalCuspChartData (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] {Y : Scheme.{0}} (toBase : Y ⟶ Spec (.of O)) : Type 1 where
  L : Submodule ℤ F
  M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ
  hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ
  U : Subgroup (𝓞 F)ˣ
  hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)
  hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L
  W : Y.Opens
  hW : IsAffineOpen W
  φ : Γ(Y, W) →+* FormalRingQ0Lat L M_hi hL U hU hUL O
  hφ_inj : Function.Injective φ
  hφ_base : ∀ o : O, φ (openBaseRingHom toBase W o) = FormalRingQ0Lat.constHom O o
  c : Y
  hc_mem : c ∈ W
  ψ : Y.presheaf.stalk c →+* FormalRingQ0Lat L M_hi hL U hU hUL O
  [instLocal : IsLocalHom ψ]
  hψ_inj : Function.Injective ψ
  hψ_germ : ∀ a : Γ(Y, W), ψ (Y.presheaf.germ W c hc_mem a) = φ a
  hϖ_compat : ∀ o : O,
    ψ (Y.presheaf.germ ⊤ c trivial (toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv o))) =
      FormalRingQ0Lat.constHom O o
  hint : (formalRingQ0LatAdicLiftHom ψ).IsIntegral
  hinj : Function.Injective (formalRingQ0LatAdicLiftHom ψ)

attribute [instance] FormalCuspChartData.instLocal

namespace FormalCuspChartData

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)}

/-- Target formal `q`-expansion ring of the cusp chart `D`. -/
abbrev T (D : FormalCuspChartData (F := F) O toBase) : Type :=
  FormalRingQ0Lat D.L D.M_hi D.hL D.U D.hU D.hUL O

/-- Constant-term evaluation homomorphism `Γ(Y, D.W) →+* O`. -/
def evalHom (D : FormalCuspChartData (F := F) O toBase) : Γ(Y, D.W) →+* O :=
  (FormalRingQ0Lat.constCoeffHom O).comp D.φ

theorem evalHom_base (D : FormalCuspChartData (F := F) O toBase) (o : O) :
    D.evalHom (openBaseRingHom toBase D.W o) = o := by
  change FormalRingQ0Lat.constCoeffHom O (D.φ (openBaseRingHom toBase D.W o)) = o
  rw [D.hφ_base]
  change (if PosSupport.zero D.M_hi = PosSupport.zero D.M_hi then o else 0) = o
  simp

/-- Constant-term evaluation at the stalk `𝒪_{Y, D.c} →+* O`. -/
def evalStalkHom (D : FormalCuspChartData (F := F) O toBase) : Y.presheaf.stalk D.c →+* O :=
  (FormalRingQ0Lat.constCoeffHom O).comp D.ψ

theorem evalStalkHom_germ (D : FormalCuspChartData (F := F) O toBase) (a : Γ(Y, D.W)) :
    D.evalStalkHom (Y.presheaf.germ D.W D.c D.hc_mem a) = D.evalHom a := by
  change FormalRingQ0Lat.constCoeffHom O (D.ψ (Y.presheaf.germ D.W D.c D.hc_mem a)) = _
  rw [D.hψ_germ]; rfl

/-- Canonical `O`-section `Spec O ⟶ Y` cut out by constant-term evaluation on `D.W`. -/
def section_ (D : FormalCuspChartData (F := F) O toBase) : Spec (.of O) ⟶ Y :=
  Spec.map (CommRingCat.ofHom D.evalHom) ≫ D.hW.fromSpec

theorem section_over (D : FormalCuspChartData (F := F) O toBase) :
    D.section_ ≫ toBase = 𝟙 (Spec (.of O)) := by
  dsimp only [section_]
  rw [Category.assoc, ← specMap_openBaseRingHom toBase D.hW, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp,
    show D.evalHom.comp (openBaseRingHom toBase D.W) = RingHom.id O from RingHom.ext D.evalHom_base]
  exact Spec.map_id (CommRingCat.of O)

theorem primeIdeal_eq (D : FormalCuspChartData (F := F) O toBase) :
    D.hW.primeIdealOf ⟨D.c, D.hc_mem⟩ =
      ⟨Ideal.comap D.evalHom (maximalIdeal O), inferInstance⟩ := by
  let _ : IsLocalRing D.T := isLocalRing_formalRingQ0Lat
  refine PrimeSpectrum.ext (Ideal.ext fun a ↦ ?_)
  rw [mem_primeIdealOf_iff_not_isUnit_germ D.hW D.hc_mem a, Ideal.mem_comap, mem_maximalIdeal,
    mem_nonunits_iff]
  have hloc_ψ : IsUnit (Y.presheaf.germ D.W D.c D.hc_mem a) ↔ IsUnit (D.φ a) := by
    rw [← D.hψ_germ a]
    exact ⟨fun h ↦ h.map D.ψ, fun h ↦ isUnit_of_map_unit D.ψ _ h⟩
  rw [hloc_ψ, isUnit_iff_constCoeff_formalRingQ0Lat]; rfl

theorem section_closedPoint (D : FormalCuspChartData (F := F) O toBase) :
    D.section_ (closedPoint O) = D.c := by
  change D.hW.fromSpec (Spec.map (CommRingCat.ofHom D.evalHom) (closedPoint O)) = D.c
  have hpt : Spec.map (CommRingCat.ofHom D.evalHom) (closedPoint O) =
      D.hW.primeIdealOf ⟨D.c, D.hc_mem⟩ := by rw [D.primeIdeal_eq]; rfl
  rw [hpt]; exact D.hW.fromSpec_primeIdealOf ⟨D.c, D.hc_mem⟩

/-- **Finite-cover cusp-chart transfer (`hint` + `hinj`):** transfers a `FormalCuspChartData`
along ANY finite morphism `toZ : Y ⟶ Z` over `Spec O` from an integral, normal, locally Noetherian
G-ring scheme `Y`, given an injective integral transition `ι_T : D_Z.T →+* T'` and a compatible
function-field `q`-expansion `qExpK : K(Y) →+* FractionRing T'`. -/
def ofFiniteCover
    {Z : Scheme.{0}} {toBase_Z : Z ⟶ Spec (.of O)} [IsLocallyNoetherian Z]
    (D_Z : FormalCuspChartData (F := F) O toBase_Z)
    (hdim_Z : ringKrullDim (Z.presheaf.stalk D_Z.c) ≤ ringKrullDim D_Z.T)
    [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian Y]
    (hnorm_Y : IsNormalScheme Y) (hgring_Y : ∀ y : Y, IsGRing (Y.presheaf.stalk y))
    (toZ : Y ⟶ Z) [IsFinite toZ] (htoZ_over : toZ ≫ toBase_Z = toBase)
    (hW_ne : Nonempty (toZ ⁻¹ᵁ D_Z.W))
    {L' : Submodule ℤ F} {M_hi' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL' : L' ≤ ((M_hi' : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U' : Subgroup (𝓞 F)ˣ} {hU' : U' ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL' : ∀ u ∈ U', ∀ ν ∈ L', ((u : (𝓞 F)ˣ) : F) * ν ∈ L'}
    (ι_T : D_Z.T →+* FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O)
    (hι_inj : Function.Injective ι_T) (hι_int : ι_T.IsIntegral)
    (hι_const : ∀ o : O, ι_T (FormalRingQ0Lat.constHom O o) = FormalRingQ0Lat.constHom O o)
    (qExpK : Y.functionField →+* FractionRing (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O))
    (hqExpK : ∀ b : Γ(Z, D_Z.W),
      qExpK (Y.germToFunctionField (toZ ⁻¹ᵁ D_Z.W) (toZ.app D_Z.W b)) =
        algebraMap _ _ (ι_T (D_Z.φ b))) :
    FormalCuspChartData (F := F) O toBase := by
  let T' := FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O
  have _ : IsDomain D_Z.T := isDomain_formalRingQ0Lat
  have _ : IsDomain T' := isDomain_formalRingQ0Lat
  have _ : IsIntegrallyClosed T' := isIntegrallyClosed_formalRingQ0Lat_of_dvr
  let _ : IsLocalRing D_Z.T := isLocalRing_formalRingQ0Lat
  let _ : IsLocalRing T' := isLocalRing_formalRingQ0Lat
  have _ : IsLocalHom ι_T := hι_int.isLocalHom hι_inj
  let W_Y : Y.Opens := toZ ⁻¹ᵁ D_Z.W
  have hW_Y : IsAffineOpen W_Y := D_Z.hW.preimage toZ
  let φ_Y : Γ(Y, W_Y) →+* T' :=
    finiteCoverSectionHom toZ D_Z.hW hW_ne (ι_T.comp D_Z.φ) qExpK hqExpK
  have hφ_inj : Function.Injective φ_Y :=
    finiteCoverSectionHom_injective toZ D_Z.hW hW_ne (ι_T.comp D_Z.φ) qExpK hqExpK
  have hφ_comp (b : Γ(Z, D_Z.W)) : φ_Y (toZ.app D_Z.W b) = ι_T (D_Z.φ b) :=
    finiteCoverSectionHom_comp toZ D_Z.hW hW_ne (ι_T.comp D_Z.φ) qExpK hqExpK b
  have hφ_base (o : O) : φ_Y (openBaseRingHom toBase W_Y o) = FormalRingQ0Lat.constHom O o := by
    rw [← openBaseRingHom_comp_app toZ toBase toBase_Z htoZ_over D_Z.W o, hφ_comp, D_Z.hφ_base,
      hι_const]
  let c_Y : Y := affineChartCuspPoint hW_Y φ_Y
  have hc_Y_mem : c_Y ∈ W_Y := affineChartCuspPoint_mem hW_Y φ_Y
  have hc_Z_mem : toZ c_Y ∈ D_Z.W := hc_Y_mem
  let ψ_Y : Y.presheaf.stalk c_Y →+* T' := affineChartCuspStalkHom hW_Y φ_Y
  have _ : IsLocalHom ψ_Y := isLocalHom_affineChartCuspStalkHom hW_Y φ_Y
  have hψ_inj : Function.Injective ψ_Y := affineChartCuspStalkHom_injective hW_Y φ_Y hφ_inj
  have hψ_germ (a : Γ(Y, W_Y)) : ψ_Y (Y.presheaf.germ W_Y c_Y hc_Y_mem a) = φ_Y a :=
    affineChartCuspStalkHom_germ hW_Y φ_Y a
  have hϖ_compat (o : O) :
      ψ_Y (Y.presheaf.germ ⊤ c_Y trivial (toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv o))) =
        FormalRingQ0Lat.constHom O o :=
    affineChartCuspStalkHom_germ_base toBase hW_Y φ_Y hφ_base o
  have htoZ_c : toZ c_Y = D_Z.c := by
    have hp_eq : D_Z.hW.primeIdealOf ⟨toZ c_Y, hc_Z_mem⟩ = D_Z.hW.primeIdealOf ⟨D_Z.c, D_Z.hc_mem⟩ := by
      rw [D_Z.primeIdeal_eq]; refine PrimeSpectrum.ext (Ideal.ext fun b ↦ ?_)
      rw [mem_primeIdealOf_iff_not_isUnit_germ D_Z.hW hc_Z_mem b, Ideal.mem_comap, mem_maximalIdeal,
        mem_nonunits_iff]
      have h1 : IsUnit (Z.presheaf.germ D_Z.W (toZ c_Y) hc_Z_mem b) ↔
          IsUnit (Y.presheaf.germ W_Y c_Y hc_Y_mem (toZ.app D_Z.W b)) := by
        rw [← Scheme.Hom.germ_stalkMap_apply toZ D_Z.W c_Y hc_Z_mem b]
        exact ⟨fun h ↦ h.map (toZ.stalkMap c_Y).hom,
          fun h ↦ isUnit_of_map_unit (toZ.stalkMap c_Y).hom _ h⟩
      have h2 : IsUnit (Y.presheaf.germ W_Y c_Y hc_Y_mem (toZ.app D_Z.W b)) ↔
          IsUnit (ι_T (D_Z.φ b)) := by
        rw [← hφ_comp, ← hψ_germ]; exact ⟨fun h ↦ h.map ψ_Y, fun h ↦ isUnit_of_map_unit ψ_Y _ h⟩
      have h3 : IsUnit (ι_T (D_Z.φ b)) ↔ IsUnit (D_Z.evalHom b) := by
        rw [show IsUnit (ι_T (D_Z.φ b)) ↔ IsUnit (D_Z.φ b) from
          ⟨fun h ↦ isUnit_of_map_unit ι_T _ h, fun h ↦ h.map ι_T⟩,
          isUnit_iff_constCoeff_formalRingQ0Lat]; rfl
      rw [h1, h2, h3]
    have hpt := congrArg D_Z.hW.fromSpec hp_eq
    rwa [D_Z.hW.fromSpec_primeIdealOf ⟨toZ c_Y, hc_Z_mem⟩,
      D_Z.hW.fromSpec_primeIdealOf ⟨D_Z.c, D_Z.hc_mem⟩] at hpt
  let e_st := eqToHom (congrArg Z.presheaf.stalk htoZ_c.symm)
  let f_st : Z.presheaf.stalk D_Z.c →+* Y.presheaf.stalk c_Y := (e_st ≫ toZ.stalkMap c_Y).hom
  have _ : IsLocalHom f_st :=
    have _ : IsLocalHom (toZ.stalkMap c_Y).hom := inferInstance
    have _ : IsLocalHom e_st.hom := isLocalHom_stalk_eqToHom htoZ_c.symm
    RingHom.isLocalHom_comp (toZ.stalkMap c_Y).hom e_st.hom
  have hf_st_germ (b : Γ(Z, D_Z.W)) :
      f_st (Z.presheaf.germ D_Z.W D_Z.c D_Z.hc_mem b) =
        Y.presheaf.germ W_Y c_Y hc_Y_mem (toZ.app D_Z.W b) := by
    change toZ.stalkMap c_Y (e_st (Z.presheaf.germ D_Z.W D_Z.c D_Z.hc_mem b)) = _
    rw [stalk_eqToHom_germ htoZ_c.symm D_Z.hc_mem b]
    exact Scheme.Hom.germ_stalkMap_apply toZ D_Z.W c_Y hc_Z_mem b
  have hψ_f_st : ψ_Y.comp f_st = ι_T.comp D_Z.ψ := by
    let _ : Algebra Γ(Z, D_Z.W) (Z.presheaf.stalk D_Z.c) :=
      (Z.presheaf.germ D_Z.W D_Z.c D_Z.hc_mem).hom.toAlgebra
    have _ : IsLocalization (D_Z.hW.primeIdealOf ⟨D_Z.c, D_Z.hc_mem⟩).asIdeal.primeCompl
        (Z.presheaf.stalk D_Z.c) := D_Z.hW.isLocalization_stalk ⟨D_Z.c, D_Z.hc_mem⟩
    refine IsLocalization.ringHom_ext (D_Z.hW.primeIdealOf ⟨D_Z.c, D_Z.hc_mem⟩).asIdeal.primeCompl
      (RingHom.ext fun b ↦ ?_)
    change ψ_Y (f_st (Z.presheaf.germ D_Z.W D_Z.c D_Z.hc_mem b)) =
      ι_T (D_Z.ψ (Z.presheaf.germ D_Z.W D_Z.c D_Z.hc_mem b))
    rw [hf_st_germ, hψ_germ, hφ_comp, D_Z.hψ_germ]
  have hle_st : (maximalIdeal (Z.presheaf.stalk D_Z.c)).map f_st ≤
      maximalIdeal (Y.presheaf.stalk c_Y) :=
    Ideal.map_le_iff_le_comap.mpr fun x hx ↦
      (mem_maximalIdeal _).mpr fun hu ↦ (mem_maximalIdeal _).mp hx (isUnit_of_map_unit f_st x hu)
  let f_hat := adicCompletionLiftQuotHom (maximalIdeal (Z.presheaf.stalk D_Z.c))
    (maximalIdeal (Y.presheaf.stalk c_Y)) f_st hle_st
  have hf_val (r : Z.presheaf.stalk D_Z.c) :
      f_hat (AdicCompletion.of _ _ r) = AdicCompletion.of _ _ (f_st r) :=
    AdicCompletion.ext fun k ↦ adicCompletionLiftQuotHom_val _ _ f_st hle_st _ k r rfl
  have hcomp_hat : (formalRingQ0LatAdicLiftHom ψ_Y).comp f_hat =
      ι_T.comp (formalRingQ0LatAdicLiftHom D_Z.ψ) := by
    have _ : IsNoetherianRing (Z.presheaf.stalk D_Z.c) := inferInstance
    refine adicCompletion_hom_eq_of_of_eq _ _ (fun m hm ↦ ?_) (fun m hm ↦ ?_) fun r ↦ ?_
    · rw [RingHom.comp_apply, hf_val, formalRingQ0LatAdicLiftHom_of]
      exact (mem_maximalIdeal _).mpr fun hu ↦
        (mem_maximalIdeal _).mp (hle_st (Ideal.mem_map_of_mem _ hm)) (isUnit_of_map_unit ψ_Y _ hu)
    · rw [RingHom.comp_apply, formalRingQ0LatAdicLiftHom_of]
      exact (mem_maximalIdeal _).mpr fun hu ↦
        (mem_maximalIdeal _).mp hm (isUnit_of_map_unit (ι_T.comp D_Z.ψ) _ hu)
    · rw [RingHom.comp_apply, RingHom.comp_apply, hf_val,
        formalRingQ0LatAdicLiftHom_of, formalRingQ0LatAdicLiftHom_of]
      exact RingHom.congr_fun hψ_f_st r
  have hint_Y : (formalRingQ0LatAdicLiftHom ψ_Y).IsIntegral := by
    have hcomp_int : ((formalRingQ0LatAdicLiftHom ψ_Y).comp f_hat).IsIntegral := by
      rw [hcomp_hat]; exact RingHom.IsIntegral.trans _ _ D_Z.hint hι_int
    intro x; obtain ⟨q, hq_mon, hq_eval⟩ := hcomp_int x
    exact ⟨q.map f_hat, hq_mon.map f_hat, by rwa [Polynomial.eval₂_map]⟩
  have hdim_Y : ringKrullDim (Y.presheaf.stalk c_Y) ≤ ringKrullDim T' := by
    have h1 := ringKrullDim_stalk_le_of_finite toZ D_Z.hW hc_Y_mem
    rw [htoZ_c] at h1
    exact h1.trans (hdim_Z.trans (ringKrullDim_le_of_isIntegral_injective ι_T hι_inj hι_int))
  have hinj_Y : Function.Injective (formalRingQ0LatAdicLiftHom ψ_Y) := by
    have _ : IsNoetherianRing (Y.presheaf.stalk c_Y) := inferInstance
    have _ : IsGRing (Y.presheaf.stalk c_Y) := hgring_Y c_Y
    have _ : IsDomain (Y.presheaf.stalk c_Y) := (isNormalScheme_iff_forall_stalk.mp hnorm_Y c_Y).1
    have _ : IsIntegrallyClosed (Y.presheaf.stalk c_Y) :=
      (isNormalScheme_iff_forall_stalk.mp hnorm_Y c_Y).2
    have _ : IsDomain (AdicCompletion (maximalIdeal (Y.presheaf.stalk c_Y)) (Y.presheaf.stalk c_Y)) :=
      (isDomain_and_isIntegrallyClosed_adicCompletion_of_isGRing (R := Y.presheaf.stalk c_Y)).1
    exact injective_adicLift_of_isIntegral_of_krullDim_le ψ_Y hint_Y hdim_Y
  exact ⟨L', M_hi', hL', U', hU', hUL', W_Y, hW_Y, φ_Y, hφ_inj, hφ_base, c_Y, hc_Y_mem,
    ψ_Y, hψ_inj, hψ_germ, hϖ_compat, hint_Y, hinj_Y⟩

end FormalCuspChartData

end FormalCuspChart

end Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
