module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme.CodimTwo
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme.NormScheme
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.ChartOrbQExpY
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.CuspChartCtx
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.PullbackAffineInd
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.ThetaMinorRelHelpers
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.SplitIfs

/-!
# Unramified-Curve `hq_eval_unr` & `AffineCuspChart` / `RMThetaUnrQExpCompat` Builders

1. `sections_pullback_affine_open_induction`: for any `sY : Y ⟶ Spec R`, `toS : R →+* S`, and
   affine open `W ⊆ Y`, any predicate on `Γ(Y ×_{Spec R} Spec S, fst ⁻¹ᵁ W)` closed under `+`, `*`,
   holding on pullbacks of `Γ(Y, W)` and constants from `S`, holds for all sections.
2. `hq_eval_unr_of_hq_eval_Y`: derives `hq_eval_unr` on `Γ(unramifiedCurve U c, p_u ⁻¹ᵁ rmThetaOpen)`
   from `hq_eval_Y` via Hartogs extension on normal `Y_tame_unr U c`, `isoUnramifiedCurve`, tensor
   induction, and `liftComplexPtBir_unique`.
3. `mkAffineCuspChart_of_evalY` & `mkRMThetaUnrQExpCompat_of_evalY`: packages `AffineCuspChart` and
   `RMThetaUnrQExpCompat` for any `compat` over `W_Y = ν ⁻¹ᵁ D₊(Sum.inl m₀)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain IsLocalRing Limits
  NumberField Opposite Over TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  New New.PointFn New.LineBundle
open scoped nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section UnramifiedEval

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma mkPuncturedQExpHom_appLE {T : Type} [CommRing T] [IsNoetherianRing T] [IsDomain T]
    [IsIntegrallyClosed T] (I : Ideal T)
    (hcodim : ∀ x ∉ formalPuncturedSpec T I, 2 ≤ Order.coheight x)
    {Z₁ Z₂ : Scheme.{0}} (ι : (formalPuncturedSpec T I).toScheme ⟶ Z₁) (f : Z₁ ⟶ Z₂)
    {W₂ : Z₂.Opens} {W₁ : Z₁.Opens} (hW : W₁ ≤ f ⁻¹ᵁ W₂)
    (hle₁ : ⊤ ≤ ι ⁻¹ᵁ W₁) (hle₂ : ⊤ ≤ (ι ≫ f) ⁻¹ᵁ W₂) (s : Γ(Z₂, W₂)) :
    mkPuncturedQExpHom I hcodim ι W₁ hle₁ ((f.appLE W₂ W₁ hW).hom s) =
      mkPuncturedQExpHom I hcodim (ι ≫ f) W₂ hle₂ s := by
  apply puncturedFun_injective_of_hcodim I hcodim
  rw [← puncturedFun_mkPuncturedQExpHom, ← puncturedFun_mkPuncturedQExpHom,
    appLE_comp_theta ι f hW hle₁ s]

private lemma mkPuncturedQExpHom_congr_mor {T : Type} [CommRing T] [IsNoetherianRing T] [IsDomain T]
    [IsIntegrallyClosed T] (I : Ideal T)
    (hcodim : ∀ x ∉ formalPuncturedSpec T I, 2 ≤ Order.coheight x)
    {Z : Scheme.{0}} {m₁ m₂ : (formalPuncturedSpec T I).toScheme ⟶ Z} (hm : m₁ = m₂)
    {W : Z.Opens} (l₁ : ⊤ ≤ m₁ ⁻¹ᵁ W) (l₂ : ⊤ ≤ m₂ ⁻¹ᵁ W) (s : Γ(Z, W)) :
    mkPuncturedQExpHom I hcodim m₁ W l₁ s = mkPuncturedQExpHom I hcodim m₂ W l₂ s := by
  cases hm; rfl

private lemma mkPuncturedQExpHom_specMap {T S : Type} [CommRing T] [IsNoetherianRing T] [IsDomain T]
    [IsIntegrallyClosed T] [CommRing S] (I : Ideal T)
    (hcodim : ∀ x ∉ formalPuncturedSpec T I, 2 ≤ Order.coheight x) (g : S →+* T) (o : S) :
    let hle : (⊤ : (formalPuncturedSpec T I).toScheme.Opens) ≤
        ((formalPuncturedSpec T I).ι ≫ Spec.map (CommRingCat.ofHom g)) ⁻¹ᵁ ⊤ := by simp
    mkPuncturedQExpHom I hcodim ((formalPuncturedSpec T I).ι ≫ Spec.map (CommRingCat.ofHom g)) ⊤
      hle ((Scheme.ΓSpecIso (.of S)).inv o) = g o := by
  intro hle
  apply puncturedFun_injective_of_hcodim I hcodim
  refine (puncturedFun_mkPuncturedQExpHom I hcodim _ ⊤ hle _).symm.trans ?_
  have h1 : (((formalPuncturedSpec T I).ι ≫ Spec.map (CommRingCat.ofHom g)).appLE ⊤ ⊤ hle).hom
        ((Scheme.ΓSpecIso (.of S)).inv o) =
      ((formalPuncturedSpec T I).ι.appLE ⊤ ⊤ (by simp)).hom
        (((Spec.map (CommRingCat.ofHom g)).appLE ⊤ ⊤ (by simp)).hom
          ((Scheme.ΓSpecIso (.of S)).inv o)) :=
    (appLE_comp_theta (formalPuncturedSpec T I).ι (Spec.map (CommRingCat.ofHom g)) (V := ⊤)
      (by simp) (by simp) _).symm
  rw [h1]
  change (formalPuncturedSpec T I).ι.appTop.hom
    ((Spec.map (CommRingCat.ofHom g)).appTop.hom ((Scheme.ΓSpecIso (.of S)).inv o)) = _
  exact congrArg (formalPuncturedSpec T I).ι.appTop.hom
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom g)) o).symm

private lemma hq_eval_pullback_affine_open {R S : Type} [CommRing R] [CommRing S] [IsDomain S]
    (toS : R →+* S) (φS : S →+* ℂ)
    {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of R)) (W_Y : Y.Opens) (hW_Y : IsAffineOpen W_Y)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_grp : Subgroup (𝓞 F)ˣ} {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    [IsNoetherianRing (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL S)]
    [IsDomain (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL S)]
    [IsIntegrallyClosed (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL S)]
    (hcodim : ∀ x ∉ formalPuncturedSpec (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL S)
      (FormalRingQ0Lat.augIdeal S), 2 ≤ Order.coheight x)
    (ι_pb : (formalPuncturedSpec (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL S)
      (FormalRingQ0Lat.augIdeal S)).toScheme ⟶ pullback sY (Spec.map (CommRingCat.ofHom toS)))
    (hι_snd : ι_pb ≫ pullback.snd sY (Spec.map (CommRingCat.ofHom toS)) =
      (formalPuncturedSpec (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL S)
        (FormalRingQ0Lat.augIdeal S)).ι ≫
        Spec.map (CommRingCat.ofHom (FormalRingQ0Lat.constHom S)))
    (hle_pb : ⊤ ≤ ι_pb ⁻¹ᵁ (pullback.fst sY (Spec.map (CommRingCat.ofHom toS)) ⁻¹ᵁ W_Y))
    (ι_Y' : (formalPuncturedSpec (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL S)
      (FormalRingQ0Lat.augIdeal S)).toScheme ⟶ Y)
    (hι_fst : ι_pb ≫ pullback.fst sY (Spec.map (CommRingCat.ofHom toS)) = ι_Y')
    (hle_Y' : ⊤ ≤ ι_Y' ⁻¹ᵁ W_Y)
    (q_pb : HilbertHalfSpace F → (Spec (.of ℂ) ⟶ pullback sY (Spec.map (CommRingCat.ofHom toS))))
    (q_Y' : HilbertHalfSpace F → (Spec (.of ℂ) ⟶ Y))
    (hq_fst : ∀ τ, q_pb τ ≫ pullback.fst sY (Spec.map (CommRingCat.ofHom toS)) = q_Y' τ)
    (hq_snd : ∀ τ, q_pb τ ≫ pullback.snd sY (Spec.map (CommRingCat.ofHom toS)) =
      Spec.map (CommRingCat.ofHom φS))
    (hev_Y : ∀ f : Γ(Y, W_Y), ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
      LandsIn (q_Y' τ) W_Y ∧
        QSeriesEvalP3 (TateCuspData.mapFormalQSeries φS
          (mkPuncturedQExpHom (FormalRingQ0Lat.augIdeal S) hcodim ι_Y' W_Y hle_Y' f).1.1) τ
          (ofSection f (.of ℂ) (q_Y' τ)))
    (s : Γ(pullback sY (Spec.map (CommRingCat.ofHom toS)),
      pullback.fst sY (Spec.map (CommRingCat.ofHom toS)) ⁻¹ᵁ W_Y)) :
    ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
      LandsIn (q_pb τ) (pullback.fst sY (Spec.map (CommRingCat.ofHom toS)) ⁻¹ᵁ W_Y) ∧
        QSeriesEvalP3 (TateCuspData.mapFormalQSeries φS
          (mkPuncturedQExpHom (FormalRingQ0Lat.augIdeal S) hcodim ι_pb _ hle_pb s).1.1) τ
          (ofSection s (.of ℂ) (q_pb τ)) := by
  let I_a := FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
    (U := U_grp) (hU := hU) (hUL := hUL) S
  let pr := pullback.fst sY (Spec.map (CommRingCat.ofHom toS))
  let sb := pullback.snd sY (Spec.map (CommRingCat.ofHom toS))
  let W_u := pr ⁻¹ᵁ W_Y
  let qE := mkPuncturedQExpHom I_a hcodim ι_pb W_u hle_pb
  let P_eval (x : Γ(pullback sY (Spec.map (CommRingCat.ofHom toS)), W_u)) : Prop :=
    ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
      LandsIn (q_pb τ) W_u ∧
        QSeriesEvalP3 (TateCuspData.mapFormalQSeries φS (qE x).1.1) τ (ofSection x (.of ℂ) (q_pb τ))
  refine sections_pullback_affine_open_induction toS sY W_Y hW_Y P_eval
    (fun x y hx hy ↦ by
      filter_upwards [hx, hy] with τ ⟨hL, hqx⟩ ⟨_, hqy⟩
      refine ⟨hL, ?_⟩
      change QSeriesEvalP3 (TateCuspData.mapFormalQSeries φS (qE (x + y)).1.1) τ
        (ofSection (x + y) (.of ℂ) (q_pb τ))
      rw [map_add, show (qE x + qE y).1.1 = (qE x).1.1 + (qE y).1.1 from rfl, map_add,
        show ofSection (x + y) (.of ℂ) (q_pb τ) =
          ofSection x (.of ℂ) (q_pb τ) + ofSection y (.of ℂ) (q_pb τ) from
          map_add (evalAtComplexPoint (q_pb τ) hL) x y]
      exact qSeriesEvalP3_add hqx hqy)
    (fun x y hx hy ↦ by
      filter_upwards [hx, hy] with τ ⟨hL, hqx⟩ ⟨_, hqy⟩
      refine ⟨hL, ?_⟩
      change QSeriesEvalP3 (TateCuspData.mapFormalQSeries φS (qE (x * y)).1.1) τ
        (ofSection (x * y) (.of ℂ) (q_pb τ))
      rw [map_mul, show (qE x * qE y).1.1 = (qE x).1.1 * (qE y).1.1 from rfl, map_mul,
        show ofSection (x * y) (.of ℂ) (q_pb τ) =
          ofSection x (.of ℂ) (q_pb τ) * ofSection y (.of ℂ) (q_pb τ) from
          map_mul (evalAtComplexPoint (q_pb τ) hL) x y]
      exact qSeriesEvalP3_mul hqx hqy)
    (fun f ↦ by
      have happ : (pr.app W_Y).hom f = (pr.appLE W_Y W_u le_rfl).hom f := by
        change _ = (pr.app W_Y ≫ (pullback sY (Spec.map (CommRingCat.ofHom toS))).presheaf.map (𝟙 _)) f
        rw [CategoryTheory.Functor.map_id, Category.comp_id]
      have hq_eq : qE ((pr.app W_Y).hom f) =
          mkPuncturedQExpHom I_a hcodim ι_Y' W_Y hle_Y' f := by
        rw [happ]
        exact (mkPuncturedQExpHom_appLE I_a hcodim ι_pb pr le_rfl hle_pb hle_pb f).trans
          (mkPuncturedQExpHom_congr_mor I_a hcodim hι_fst hle_pb hle_Y' f)
      filter_upwards [hev_Y f] with τ ⟨hτW, hτQ⟩
      have hτu : LandsIn (q_pb τ) W_u := landsIn_preimage.mpr (by rwa [hq_fst τ])
      refine ⟨hτu, ?_⟩
      rw [hq_eq, happ, ofSection_appLE (x := q_pb τ) pr le_rfl f hτu, hq_fst τ]
      exact hτQ)
    (fun o ↦ by
      have hq_o : qE ((sb.appLE ⊤ W_u (fun _ _ ↦ Set.mem_univ _)).hom ((Scheme.ΓSpecIso (.of S)).inv o)) =
          FormalRingQ0Lat.constHom S o :=
        (mkPuncturedQExpHom_appLE I_a hcodim ι_pb sb (fun _ _ ↦ Set.mem_univ _) hle_pb
          (fun _ _ ↦ Set.mem_univ _) _).trans
        ((mkPuncturedQExpHom_congr_mor I_a hcodim hι_snd _ (fun _ _ ↦ Set.mem_univ _) _).trans
          (mkPuncturedQExpHom_specMap I_a hcodim (FormalRingQ0Lat.constHom S) o))
      filter_upwards [hev_Y (0 : Γ(Y, W_Y))] with τ ⟨hτW, _⟩
      have hτu : LandsIn (q_pb τ) W_u := landsIn_preimage.mpr (by rwa [hq_fst τ])
      refine ⟨hτu, ?_⟩
      rw [hq_o, ofSection_appLE (x := q_pb τ) sb (fun _ _ ↦ Set.mem_univ _) _ hτu, hq_snd τ]
      have hev_o : ofSection ((Scheme.ΓSpecIso (.of S)).inv o) (.of ℂ)
          (Spec.map (CommRingCat.ofHom φS)) = φS o := by
        rw [ofSection_eq New.landsIn_top]
        change (Scheme.ΓSpecIso (.of ℂ)).hom
          ((Spec.map (CommRingCat.ofHom φS)).appTop.hom ((Scheme.ΓSpecIso (.of S)).inv o)) = _
        exact (congrArg (Scheme.ΓSpecIso (.of ℂ)).hom
          (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φS)) o).symm).trans
          (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of ℂ)).inv_hom_id (φS o))
      have hser_o : TateCuspData.mapFormalQSeries φS
            (FormalRingQ0Lat.constHom (L := L) (M_hi := M_hi) (hL_hi := hL_hi) (U := U_grp)
              (hU := hU) (hUL := hUL) S o).1.1 =
          FormalQSeries.constHom (φS o) := by
        classical
        apply FormalQSeries.ext; funext ν
        change φS (if ν = PosSupport.zero M_hi then o else 0) =
          if ν = PosSupport.zero M_hi then φS o else 0
        split_ifs <;> simp
      rw [hev_o, hser_o]; exact qSeriesEvalP3_constHom (φS o) τ) s

private lemma iso_appLE_inv_hom {Z₁ Z₂ : Scheme.{0}} (e : Z₁ ≅ Z₂)
    {W₁ : Z₁.Opens} {W₂ : Z₂.Opens} (h₁ : W₁ ≤ e.hom ⁻¹ᵁ W₂) (h₂ : W₂ ≤ e.inv ⁻¹ᵁ W₁)
    (a : Γ(Z₂, W₂)) :
    (e.inv.appLE W₁ W₂ h₂).hom ((e.hom.appLE W₂ W₁ h₁).hom a) = a := by
  rw [appLE_comp_theta e.inv e.hom h₁ h₂ a]
  have hid := (fun {m₁ m₂ : Z₂ ⟶ Z₂} (h : m₁ = m₂) (l₁ : W₂ ≤ m₁ ⁻¹ᵁ W₂) (l₂ : W₂ ≤ m₂ ⁻¹ᵁ W₂) ↦
    show (m₁.appLE W₂ W₂ l₁).hom a = (m₂.appLE W₂ W₂ l₂).hom a by cases h; rfl)
    e.inv_hom_id (h₂.trans (e.inv.preimage_mono h₁)) le_rfl
  rw [hid]; change (𝟙 _ ≫ Z₂.presheaf.map (𝟙 _)) a = a
  rw [Category.id_comp, CategoryTheory.Functor.map_id]; rfl

private lemma qSeriesEvalP3_congr_T {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_grp : Subgroup (𝓞 F)ˣ} {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {S : Type} [CommRing S] (φS : S →+* ℂ)
    {t₁ t₂ : FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL S} (ht : t₁ = t₂)
    {τ : HilbertHalfSpace F} {v₁ v₂ : ℂ} (hv : v₁ = v₂)
    (h : QSeriesEvalP3 (TateCuspData.mapFormalQSeries φS t₂.1.1) τ v₂) :
    QSeriesEvalP3 (TateCuspData.mapFormalQSeries φS t₁.1.1) τ v₁ := by
  cases ht; cases hv; exact h

/-- Derives `hq_eval_unr` on `Γ(unramifiedCurve U c, unramifiedToUab ⁻¹ᵁ rmThetaOpen X m₀)` from
`hq_eval_Y` on `W_Y = ν ⁻¹ᵁ D₊(Sum.inl m₀)` via Hartogs extension on normal `Y_tame_unr U c` and
`sections_pullback_affine_open_induction`. -/
theorem hq_eval_unr_of_hq_eval_Y (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (m₀ : RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1))
    (B : BirationalFiniteToAbelianData U c)
    (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    (γ_cusp : GL (Fin 2) F)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_grp : Subgroup (𝓞 F)ˣ} {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    [IsNoetherianRing (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL U.S.OUnr)]
    [IsDomain (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL U.S.OUnr)]
    [IsIntegrallyClosed (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL U.S.OUnr)]
    (hcodim : ∀ x ∉ formalPuncturedSpec (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL U.S.OUnr)
      (FormalRingQ0Lat.augIdeal U.S.OUnr), 2 ≤ Order.coheight x) :
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : IsDedekindDomain U.G.OGlob := U.G.isDedekindDomain_OGlob
    letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
    let W_Y : (U.G.Y c).Opens := rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c) ⁻¹ᵁ
      (rmAugC0Bundle (U.G.C0_aug c)).opens (Sum.inl m₀)
    let U_Y : (U.G.Y c).Opens := augMinCompactOpen (U.G.X c) (U.G.C_aug c)
    let p_ab := finiteToAbelianOfRmMinCompactAug (U.G.X c) (U.G.C_aug c) (U.G.hA3 c)
    ∀ (ι_unr : (formalPuncturedSpec (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL U.S.OUnr)
        (FormalRingQ0Lat.augIdeal U.S.OUnr)).toScheme ⟶ unramifiedCurve U c)
      (_hι_base : ι_unr ≫ unramifiedToBase U c =
        (formalPuncturedSpec (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL U.S.OUnr)
          (FormalRingQ0Lat.augIdeal U.S.OUnr)).ι ≫
          Spec.map (CommRingCat.ofHom (FormalRingQ0Lat.constHom U.S.OUnr)))
      (hle_Y : (⊤ : (formalPuncturedSpec (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL U.S.OUnr)
          (FormalRingQ0Lat.augIdeal U.S.OUnr)).toScheme.Opens) ≤
        ((ι_unr ≫ unramifiedToOpen U c) ≫ U_Y.ι) ⁻¹ᵁ W_Y)
      (hle_u : (⊤ : (formalPuncturedSpec (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL U.S.OUnr)
          (FormalRingQ0Lat.augIdeal U.S.OUnr)).toScheme.Opens) ≤
        ι_unr ⁻¹ᵁ (unramifiedToUab U c ⁻¹ᵁ rmThetaOpen (U.G.X c) m₀))
      (q_Y : HilbertHalfSpace F → (Spec (.of ℂ) ⟶ U_Y.toScheme))
      (_hq_ab : ∀ τ, q_Y τ ≫ p_ab = (U.G.X c).ηU (γ_cusp • τ))
      (_hq_eval_Y : ∀ f : Γ(U.G.Y c, W_Y), ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
        LandsIn (q_Y τ ≫ U_Y.ι) W_Y ∧
          QSeriesEvalP3 (TateCuspData.mapFormalQSeries φO
            (mkPuncturedQExpHom (FormalRingQ0Lat.augIdeal U.S.OUnr) hcodim
              ((ι_unr ≫ unramifiedToOpen U c) ≫ U_Y.ι) W_Y hle_Y f).1.1) τ
            (ofSection f (.of ℂ) (q_Y τ ≫ U_Y.ι)))
      (a : Γ(unramifiedCurve U c, unramifiedToUab U c ⁻¹ᵁ rmThetaOpen (U.G.X c) m₀)),
      ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
        ∀ (hτ_bir : B.H_bir (fun w ↦ ((γ_cusp • τ) w : ℂ)) ≠ 0),
          ∃ _hτ : LandsIn ((U.G.X c).ηU (γ_cusp • τ)) (rmThetaOpen (U.G.X c) m₀),
            QSeriesEvalP3 (TateCuspData.mapFormalQSeries φO
              (mkPuncturedQExpHom (FormalRingQ0Lat.augIdeal U.S.OUnr) hcodim ι_unr
                (unramifiedToUab U c ⁻¹ᵁ rmThetaOpen (U.G.X c) m₀) hle_u a).1.1) τ
              (ofSection a (.of ℂ) (liftComplexPtBir U c B φO hφO (γ_cusp • τ) hτ_bir)) := by
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : IsDedekindDomain U.G.OGlob := U.G.isDedekindDomain_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  intro W_Y U_Y p_ab ι_unr hι_base hle_Y hle_u q_Y hq_ab hq_eval_Y a
  let X := U.G.X c; let C_aug := U.G.C_aug c; let C0 := U.G.C0_aug c
  have : IsFinite (rmMinCompactAugToNull X C_aug) :=
    (isFinite_and_isProper_rmMinCompactAug X C_aug (U.G.hA3 c)).1
  have hW_Y_aff : IsAffineOpen W_Y :=
    (((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl m₀)).1).preimage _
  let pr := prY_tame_unr U c
  let sb := sY_tame_unr U c
  let W_u : (Y_tame_unr U c).Opens := pr ⁻¹ᵁ W_Y
  let e_iso := isoUnramifiedCurve U c
  let j_u : unramifiedCurve U c ⟶ Y_tame_unr U c := e_iso.inv ≫ (U_tame_unr U c).ι
  have hj_pr : j_u ≫ pr = unramifiedToOpen U c ≫ U_Y.ι :=
    (congrArg (· ≫ pr) (IsOpenImmersion.lift_fac (U_tame_unr U c).ι _ _)).trans
      (pullback.lift_fst _ _ _)
  have hj_sb : j_u ≫ sb = unramifiedToBase U c :=
    (congrArg (· ≫ sb) (IsOpenImmersion.lift_fac (U_tame_unr U c).ι _ _)).trans
      (pullback.lift_snd _ _ _)
  have hle_Wu : (⊤ : (formalPuncturedSpec (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL U.S.OUnr)
      (FormalRingQ0Lat.augIdeal U.S.OUnr)).toScheme.Opens) ≤ (ι_unr ≫ j_u) ⁻¹ᵁ W_u := by
    intro x _
    change (ι_unr ≫ j_u ≫ pr) x ∈ W_Y
    rw [hj_pr, ← Category.assoc]; exact hle_Y (Set.mem_univ x)
  have h_ab_base : rmAugNullMapToC0 X C0 ≫ C0.scheme.hom = X.U_ab.ι ≫ (U.G.C c).scheme.hom := by
    rw [← Over.w (C0.proj ()), ← Category.assoc, rmAugNullMapToC0_comp_proj]
    exact rmAugNullMap_snd X
  have hp_base : p_ab ≫ X.U_ab.ι ≫ (U.G.C c).scheme.hom = U_Y.ι ≫ U.G.sY c := by
    rw [← h_ab_base, ← Category.assoc, finiteToAbelianOfRmMinCompactAug_comp X C_aug (U.G.hA3 c),
      Category.assoc]
  have hqu_cond (τ : HilbertHalfSpace F) :
      q_Y τ ≫ (U_Y.ι ≫ U.G.sY c) = Spec.map (CommRingCat.ofHom φO) ≫ unramifiedBaseMap U := by
    rw [← hp_base, ← Category.assoc, hq_ab τ, ← Category.assoc, X.ηU_eq,
      ((U.G.C c).point (γ_cusp • τ)).w, unramifiedBaseMap, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, hφO]; rfl
  let q_u (τ : HilbertHalfSpace F) : Spec (.of ℂ) ⟶ unramifiedCurve U c :=
    pullback.lift (q_Y τ) (Spec.map (CommRingCat.ofHom φO)) (hqu_cond τ)
  have hqu_pr (τ) : (q_u τ ≫ j_u) ≫ pr = q_Y τ ≫ U_Y.ι := by
    rw [Category.assoc, hj_pr, ← Category.assoc]; exact congrArg (· ≫ U_Y.ι) (pullback.lift_fst _ _ _)
  have hqu_sb (τ) : (q_u τ ≫ j_u) ≫ sb = Spec.map (CommRingCat.ofHom φO) := by
    rw [Category.assoc, hj_sb]; exact pullback.lift_snd _ _ _
  have hqu_ab (τ) : q_u τ ≫ unramifiedToUab U c = X.ηU (γ_cusp • τ) := by
    change q_u τ ≫ (unramifiedToOpen U c ≫ p_ab) = _
    rw [← Category.assoc, show q_u τ ≫ unramifiedToOpen U c = q_Y τ from pullback.lift_fst _ _ _]
    exact hq_ab τ
  have hP_all (s : Γ(Y_tame_unr U c, W_u)) :=
    hq_eval_pullback_affine_open U.S.toUnr φO (U.G.sY c) W_Y hW_Y_aff hcodim (ι_unr ≫ j_u)
      (by rw [Category.assoc, hj_sb, hι_base]) hle_Wu
      ((ι_unr ≫ unramifiedToOpen U c) ≫ U_Y.ι) (by rw [Category.assoc, hj_pr, Category.assoc]) hle_Y
      (fun τ ↦ q_u τ ≫ j_u) (fun τ ↦ q_Y τ ≫ U_Y.ι) hqu_pr hqu_sb hq_eval_Y s
  -- Hartogs extension of `a` from `unramifiedCurve U c` to `W_u ⊆ Y_tame_unr U c`.
  have : IsNormalScheme (Y_tame_unr U c) := isNormalScheme_Y_tame_unr U c
  have : IsProper (sY_tame_unr U c) := isProper_sY_tame_unr U c
  let : IsLocallyNoetherian (Y_tame_unr U c) := LocallyOfFiniteType.isLocallyNoetherian (sY_tame_unr U c)
  have hpre_j : j_u ⁻¹ᵁ W_u = unramifiedToUab U c ⁻¹ᵁ rmThetaOpen X m₀ := by
    change j_u ⁻¹ᵁ (pr ⁻¹ᵁ W_Y) = (unramifiedToOpen U c ≫ p_ab) ⁻¹ᵁ rmThetaOpen X m₀
    rw [← Scheme.Hom.comp_preimage, hj_pr, Scheme.Hom.comp_preimage,
      Scheme.Hom.comp_preimage, preimage_rmThetaOpen_eq_preimage_WY U.G c m₀]
  have hpre_e : (U_tame_unr U c).ι ⁻¹ᵁ W_u ≤
      e_iso.hom ⁻¹ᵁ (unramifiedToUab U c ⁻¹ᵁ rmThetaOpen X m₀) := by
    rw [← hpre_j, ← Scheme.Hom.comp_preimage]
    change (U_tame_unr U c).ι ⁻¹ᵁ W_u ≤ (e_iso.hom ≫ (e_iso.inv ≫ (U_tame_unr U c).ι)) ⁻¹ᵁ W_u
    rw [Iso.hom_inv_id_assoc]
  let a_U : Γ((U_tame_unr U c).toScheme, (U_tame_unr U c).ι ⁻¹ᵁ W_u) :=
    (e_iso.hom.appLE _ _ hpre_e).hom a
  have hsurj := hartogs_app_surjective_on_open (U_tame_unr U c)
    (fun x hx ↦ two_le_coheight_baseChange_rmMinCompactAug_boundary U.S.toUnr U.G.hιO hg
      X C_aug (U.G.hA3 c) U.S.flat_toUnr x hx) W_u
  obtain ⟨s, hs⟩ := hsurj a_U
  have hs_j : (j_u.appLE W_u _ hpre_j.ge).hom s = a := by
    have h1 : ((U_tame_unr U c).ι.appLE W_u _ le_rfl).hom s = a_U := by
      change ((U_tame_unr U c).ι.app W_u ≫ (U_tame_unr U c).toScheme.presheaf.map (𝟙 _)) s = a_U
      rw [CategoryTheory.Functor.map_id, Category.comp_id]; exact hs
    have hle_inv : unramifiedToUab U c ⁻¹ᵁ rmThetaOpen X m₀ ≤
        e_iso.inv ⁻¹ᵁ ((U_tame_unr U c).ι ⁻¹ᵁ W_u) := hpre_j.ge
    calc (j_u.appLE W_u _ hpre_j.ge).hom s
        = (e_iso.inv.appLE _ _ hle_inv).hom (((U_tame_unr U c).ι.appLE W_u _ le_rfl).hom s) :=
            (appLE_comp_theta e_iso.inv (U_tame_unr U c).ι le_rfl hle_inv s).symm
      _ = (e_iso.inv.appLE _ _ hle_inv).hom ((e_iso.hom.appLE _ _ hpre_e).hom a) := by rw [h1]
      _ = a := iso_appLE_inv_hom e_iso hpre_e hle_inv a
  have hq_a := mkPuncturedQExpHom_appLE (FormalRingQ0Lat.augIdeal U.S.OUnr) hcodim
    ι_unr j_u hpre_j.ge hle_u hle_Wu s
  filter_upwards [hP_all s] with τ ⟨hτu, hτQ⟩ hτ_bir
  have hqu_eq : q_u τ = liftComplexPtBir U c B φO hφO (γ_cusp • τ) hτ_bir :=
    liftComplexPtBir_unique U c B φO hφO hτ_bir (q_u τ) (hqu_ab τ) (pullback.lift_snd _ _ _)
  have hτ_pre : LandsIn (q_u τ) (unramifiedToUab U c ⁻¹ᵁ rmThetaOpen X m₀) := by
    rw [← hpre_j]; exact landsIn_preimage.mpr hτu
  have hτ_ab : LandsIn (X.ηU (γ_cusp • τ)) (rmThetaOpen X m₀) := by
    rw [← hqu_ab τ]; exact landsIn_preimage.mp hτ_pre
  refine ⟨hτ_ab, ?_⟩
  rw [← hqu_eq, ← hs_j]
  exact qSeriesEvalP3_congr_T φO hq_a (ofSection_appLE (x := q_u τ) j_u hpre_j.ge s hτ_pre) hτQ

end UnramifiedEval

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
