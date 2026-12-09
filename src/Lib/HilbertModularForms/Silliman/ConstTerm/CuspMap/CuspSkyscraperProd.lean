module

public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticAndCuspBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.ClosedBoundary
public import Lib.HilbertModularForms.Silliman.ConstTerm.CpkBaseChange
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBoundarySheaf
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pushforward
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# Finite-Product Decomposition of `cuspSkyscraperSheaf` (`CuspMap`)

Shared sheaf-theoretic engine for Gaps 3 and 4:
1. `isClosedImmersion_sec`: every `O`-section `sec : Spec O ⟶ Y` of a proper morphism `s : Y ⟶ Spec O`
   is a closed immersion.
2. `cuspSkyscraperProj` & `isLimit_cuspSkyscraperFan`: under `hpos` (admissible odd weight `k`),
   exhibits `cuspSkyscraperSheaf CB.iBdry_O (C_pkSpace p k 𝔫 O)` as the finite product
   `∏_{c : CuspPUnramFin p 𝔫} (pushforward (sec c)).obj (tilde (ModuleCat.of O O))`.
3. `cuspSkyscraperProj_diamond`: computes the exact action of `cuspSkyscraperAction CB.iBdry_O
   (cuspBdryDiamondAction ...)` on each cusp factor `c` (permuting `c ↦ c · 𝔞` with sign `borelSign`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing IsLocalRing Limits NumberField Opposite TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap

section SectionClosedImmersion

/-- Every section `sec : Spec O ⟶ Y` of a proper morphism `s : Y ⟶ Spec O` is a closed immersion. -/
theorem isClosedImmersion_sec {O : Type} [CommRing O] {Y : Scheme.{0}} {s : Y ⟶ Spec (.of O)}
    [IsProper s] (sec : Spec (.of O) ⟶ Y) (hsec_over : sec ≫ s = 𝟙 (Spec (.of O))) :
    IsClosedImmersion sec := by
  have hmono : Mono sec := mono_of_mono_fac hsec_over
  have : IsProper (sec ≫ s) := by rw [hsec_over]; infer_instance
  have : IsProper sec := IsProper.of_comp sec s
  exact (IsClosedImmersion.iff_isProper_and_mono sec).mpr ⟨inferInstance, hmono⟩

end SectionClosedImmersion

section CuspSkyscraperFan

variable {F : Type} [Field F] [NumberField F]

/-- Evaluation ring hom `CB.A_O →+* O` at a cusp `c : CuspPUnramFin p 𝔫`. -/
def bdryEvalHom {O : Type} [CommRing O] {Y_O : Scheme.{0}} {s_O : Y_O ⟶ Spec (.of O)}
    {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec) (c : CuspPUnramFin p 𝔫) : CB.A_O →+* O :=
  (Pi.evalRingHom (fun _ : CuspPUnramFin p 𝔫 ↦ O) c).comp CB.σ_O.toRingHom

/-- Single-cusp `CB.A_O`-module `O_c` (scalars restricted along `bdryEvalHom CB c`). -/
abbrev cuspCoordMod {O : Type} [CommRing O] {Y_O : Scheme.{0}} {s_O : Y_O ⟶ Spec (.of O)}
    {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec) (c : CuspPUnramFin p 𝔫) : ModuleCat CB.A_O :=
  (ModuleCat.restrictScalars (bdryEvalHom CB c)).obj (ModuleCat.of O O)

/-- Single-cusp skyscraper factor `(pushforward (sec c)).obj (tilde (ModuleCat.of O O))`. -/
abbrev cuspFactorSheaf {O : Type} [CommRing O] {Y_O : Scheme.{0}}
    {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} (sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O))
    (c : CuspPUnramFin p 𝔫) : Y_O.Modules :=
  (pushforward (sec c)).obj (tilde (R := .of O) (ModuleCat.of O O))

/-- Canonical `CB.A_O`-linear coordinate evaluation `C_pkSpace p k 𝔫 O ⟶ cuspCoordMod CB c`. -/
def cuspCoordProjMod {O : Type} [CommRing O] {Y_O : Scheme.{0}} {s_O : Y_O ⟶ Spec (.of O)}
    {p : ℕ} (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰} {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec) (c : CuspPUnramFin p 𝔫) :
    letI := cuspBdryModule k CB.σ_O
    ModuleCat.of CB.A_O (C_pkSpace p k 𝔫 O) ⟶ cuspCoordMod CB c :=
  letI := cuspBdryModule k CB.σ_O
  ModuleCat.ofHom (X := ModuleCat.of CB.A_O (C_pkSpace p k 𝔫 O)) (Y := cuspCoordMod CB c)
    { toFun := fun φ ↦ φ.1 c.1.out
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun a φ ↦ cuspBdryModule_smul_out k CB.σ_O a φ c }

/-- Module-level fan exhibiting `C_pkSpace p k 𝔫 O` as the product of `cuspCoordMod CB c`. -/
def cuspCoordModFan {O : Type} [CommRing O] {Y_O : Scheme.{0}} {s_O : Y_O ⟶ Spec (.of O)}
    {p : ℕ} (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰} {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec) :
    Fan (cuspCoordMod CB) :=
  letI := cuspBdryModule k CB.σ_O
  Fan.mk (ModuleCat.of CB.A_O (C_pkSpace p k 𝔫 O)) (fun c ↦ cuspCoordProjMod k CB c)

/-- Under `hpos` and odd weight `k`, `cuspCoordModFan` is a limit cone in `ModuleCat CB.A_O`. -/
def isLimit_cuspCoordModFan {O : Type} [CommRing O] {Y_O : Scheme.{0}} {s_O : Y_O ⟶ Spec (.of O)}
    {p : ℕ} {k : ℤ} (hk : ¬ Even k) {𝔫 : (Ideal (𝓞 F))⁰}
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec)
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F)) :
    IsLimit (cuspCoordModFan k CB) := by
  let _ := cuspBdryModule k CB.σ_O
  have hk1 : Even (k - (1 : ℕ)) := by
    obtain ⟨m, hm⟩ := Int.not_even_iff_odd.mp hk
    exact ⟨m, by omega⟩
  let e := C_pkSpace_equiv_cuspPUnram_pi (R := O) (hadm := Or.inr (Or.inr hpos)) hk1
  let proj (s : Fan (cuspCoordMod CB)) (c : CuspPUnramFin p 𝔫) (x : s.pt) : O :=
    (s.π.app ⟨c⟩).hom x
  refine Fan.IsLimit.mk (cuspCoordModFan k CB)
    (fun s ↦ ModuleCat.ofHom (X := s.pt) (Y := ModuleCat.of CB.A_O (C_pkSpace p k 𝔫 O))
      { toFun := fun x ↦ e.symm (fun c ↦ proj s c x)
        map_add' := fun x y ↦ by
          apply e.injective; funext c
          rw [map_add, e.apply_symm_apply, Pi.add_apply, e.apply_symm_apply, e.apply_symm_apply]
          exact map_add (s.π.app ⟨c⟩).hom x y
        map_smul' := fun a x ↦ by
          apply e.injective; funext c
          change (e (e.symm (fun c' ↦ proj s c' (a • x)))) c =
            (a • e.symm (fun c' ↦ proj s c' x)).1 c.1.out
          rw [e.apply_symm_apply, cuspBdryModule_smul_out k CB.σ_O a]
          have hsm := (s.π.app ⟨c⟩).hom.map_smul a x
          change proj s c (a • x) = bdryEvalHom CB c a * (e (e.symm (fun c' ↦ proj s c' x))) c
          rw [e.apply_symm_apply]
          exact hsm })
    (fun s c ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      change (e (e.symm (fun c' ↦ proj s c' x))) c = proj s c x
      rw [e.apply_symm_apply])
    (fun s m hm ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      apply e.injective; funext c
      change (e (m.hom x)) c = (e (e.symm (fun c' ↦ proj s c' x))) c
      rw [e.apply_symm_apply]
      exact ConcreteCategory.congr_hom (hm c) x)

/-- Canonical isomorphism `(pushforward CB.iBdry_O).obj (tilde (cuspCoordMod CB c)) ≅
cuspFactorSheaf sec c`. -/
def cuspFactorIso {O : Type} [CommRing O] {Y_O : Scheme.{0}} {s_O : Y_O ⟶ Spec (.of O)}
    {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec) (c : CuspPUnramFin p 𝔫) :
    (pushforward CB.iBdry_O).obj (tilde (R := .of CB.A_O) (cuspCoordMod CB c)) ≅
      cuspFactorSheaf sec c :=
  (pushforward CB.iBdry_O).mapIso
      (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom (bdryEvalHom CB c))
        (ModuleCat.of O O)) ≪≫
    (pushforwardComp (Spec.map (CommRingCat.ofHom (bdryEvalHom CB c))) CB.iBdry_O).app
      (tilde (R := .of O) (ModuleCat.of O O)) ≪≫
    (pushforwardCongr (CB.hsec_factor c)).app (tilde (R := .of O) (ModuleCat.of O O))

/-- Projection morphism `cuspSkyscraperSheaf CB.iBdry_O (C_pkSpace p k 𝔫 O) ⟶ cuspFactorSheaf sec c`. -/
def cuspSkyscraperProj {O : Type} [CommRing O] {Y_O : Scheme.{0}} {s_O : Y_O ⟶ Spec (.of O)}
    {p : ℕ} (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰} {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec) (c : CuspPUnramFin p 𝔫) :
    letI := cuspBdryModule k CB.σ_O
    cuspSkyscraperSheaf CB.iBdry_O (C_pkSpace p k 𝔫 O) ⟶ cuspFactorSheaf sec c :=
  letI := cuspBdryModule k CB.σ_O
  (pushforward CB.iBdry_O).map (tilde.map (cuspCoordProjMod k CB c)) ≫ (cuspFactorIso CB c).hom

/-- Sheaf-level product fan for `cuspSkyscraperSheaf CB.iBdry_O (C_pkSpace p k 𝔫 O)`. -/
def cuspSkyscraperFan {O : Type} [CommRing O] {Y_O : Scheme.{0}} {s_O : Y_O ⟶ Spec (.of O)}
    {p : ℕ} (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰} {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec) :
    Fan (cuspFactorSheaf sec) :=
  letI := cuspBdryModule k CB.σ_O
  Fan.mk (cuspSkyscraperSheaf CB.iBdry_O (C_pkSpace p k 𝔫 O)) (fun c ↦ cuspSkyscraperProj k CB c)

/-- **Finite-Product Limit Theorem for `cuspSkyscraperSheaf`:** under `hpos` and odd weight `k`,
`cuspSkyscraperSheaf CB.iBdry_O (C_pkSpace p k 𝔫 O)` is the product of `cuspFactorSheaf sec c`
across all `c : CuspPUnramFin p 𝔫`. -/
def isLimit_cuspSkyscraperFan [NumberField.IsTotallyReal F] (P : PolarizationData F)
    {O : Type} [CommRing O] {Y_O : Scheme.{0}}
    {s_O : Y_O ⟶ Spec (.of O)} {p : ℕ} {k : ℤ} (hk : ¬ Even k) {𝔫 : (Ideal (𝓞 F))⁰}
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec)
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F)) :
    IsLimit (cuspSkyscraperFan k CB) := by
  let _ := cuspBdryModule k CB.σ_O
  let _ : Finite (CuspPUnramFin p 𝔫) := finite_cuspPUnramFin P p 𝔫
  let _ : Fintype (CuspPUnramFin p 𝔫) := Fintype.ofFinite _
  let F_comb : ModuleCat CB.A_O ⥤ Y_O.Modules :=
    tilde.functor (.of CB.A_O) ⋙ pushforward CB.iBdry_O
  have : PreservesFiniteLimits (tilde.functor (.of CB.A_O)) :=
    TauCeti.AlgebraicGeometry.preservesFiniteLimits_tildeFunctor
  have : PreservesLimits (pushforward CB.iBdry_O) :=
    (pullbackPushforwardAdjunction CB.iBdry_O).rightAdjoint_preservesLimits
  have : PreservesFiniteLimits F_comb := comp_preservesFiniteLimits _ _
  have hlim1 : IsLimit (F_comb.mapCone (cuspCoordModFan k CB)) :=
    isLimitOfPreserves F_comb (isLimit_cuspCoordModFan hk CB hpos)
  let α : Discrete.functor (cuspCoordMod CB) ⋙ F_comb ≅ Discrete.functor (cuspFactorSheaf sec) :=
    Discrete.natIso fun ⟨c⟩ ↦ cuspFactorIso CB c
  let e_cone : (Cone.postcompose α.hom).obj (F_comb.mapCone (cuspCoordModFan k CB)) ≅
      cuspSkyscraperFan k CB :=
    Cone.ext (Iso.refl _) fun ⟨c⟩ ↦ by
      dsimp only [Cone.postcompose, Functor.mapCone, cuspCoordModFan, cuspSkyscraperFan, α,
        cuspSkyscraperProj, Fan.mk, Fan.proj, Iso.refl_hom, Category.id_comp, Discrete.natIso_hom_app]
      rfl
  exact ((IsLimit.postcomposeHomEquiv α _).symm hlim1).ofIsoLimit e_cone

theorem mkAdelicCusp_out_eq {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} (c : CuspPUnramFin p 𝔫) :
    mkAdelicCusp 𝔫 c.1.out = c.1 :=
  Quotient.out_eq c.1

/-- Diamond action step on `CuspPUnramFin p 𝔫`: `c ↦ c · 𝔞`. -/
def cuspDiaAct (p : ℕ) {𝔫 : (Ideal (𝓞 F))⁰} (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
    (c : CuspPUnramFin p 𝔫) : CuspPUnramFin p 𝔫 :=
  ⟨mkAdelicCusp 𝔫 (c.1.out * scalarGL (primeToIdele 𝔫 𝔞)),
    (mem_CuspPUnram_mul_scalarGL_iff p 𝔫 (primeToIdele 𝔫 𝔞) c.1.out).mpr
      (by rw [mkAdelicCusp_out_eq]; exact c.2)⟩

/-- Chosen `borelSign` factor `ε ∈ O` when expressing `c.out * scalarGL(primeToIdele 𝔫 𝔞)` in
terms of `(cuspDiaAct p 𝔞 c).out`. -/
def cuspDiaBorelSign {O : Type} [CommRing O] (p : ℕ) (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰}
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫) : O :=
  borelSign k O (Quotient.exact (Quotient.out_eq (cuspDiaAct p 𝔞 c).1)).choose

theorem cuspDia_eval_out {O : Type} [CommRing O] {p : ℕ} (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰}
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫) (φ : C_pkSpace p k 𝔫 O) :
    (diamondCuspAction p k 𝔫 O (rayClassMk (narrowRayModulus 𝔫) 𝔞) φ).1 c.1.out =
      cuspDiaBorelSign p k 𝔞 c * φ.1 (cuspDiaAct p 𝔞 c).1.out := by
  rw [diamondCuspAction_rayClassMk]
  change φ.1 (c.1.out * scalarGL (primeToIdele 𝔫 𝔞)) = _
  have hspec := (Quotient.exact (Quotient.out_eq (cuspDiaAct p 𝔞 c).1)).choose_spec
  obtain ⟨hb, u, hu, hgu⟩ := hspec
  conv_lhs => rw [hgu]
  rw [φ.2.2.1 _ u hu, φ.2.2.2 _ _ hb]
  rfl

/-- Scalar-multiplication endomorphism on `cuspFactorSheaf sec c` by `r : O`. -/
def cuspFactorSmul {O : Type} [CommRing O] {Y_O : Scheme.{0}} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)) (c : CuspPUnramFin p 𝔫) (r : O) :
    cuspFactorSheaf sec c ⟶ cuspFactorSheaf sec c :=
  (pushforward (sec c)).map (tilde.map (R := .of O)
    (ModuleCat.ofHom (LinearMap.lsmul O O r)))

theorem sec_cuspDiaAct {O : Type} [CommRing O] {Y_O : Scheme.{0}} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (hsec_dia : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
      (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
      (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
      sec ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ = sec ⟨mkAdelicCusp 𝔫 g, hg⟩)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫) :
    sec (cuspDiaAct p 𝔞 c) = sec c := by
  have hg : mkAdelicCusp 𝔫 c.1.out ∈ CuspPUnram p 𝔫 := by rw [mkAdelicCusp_out_eq]; exact c.2
  have h1 := hsec_dia 𝔞 c.1.out hg (cuspDiaAct p 𝔞 c).2
  rwa [show (⟨mkAdelicCusp 𝔫 c.1.out, hg⟩ : CuspPUnramFin p 𝔫) = c from
    Subtype.ext (mkAdelicCusp_out_eq c)] at h1

private lemma pushforward_congr_comp_comm {X Y Z : Scheme.{0}}
    {f₁ f₂ : X ⟶ Y} (hf : f₁ = f₂) (g : Y ⟶ Z) {h₁ h₂ : X ⟶ Z}
    (hh₁ : f₁ ≫ g = h₁) (hh₂ : f₂ ≫ g = h₂) (hh : h₁ = h₂)
    {M N : X.Modules} (α : M ⟶ N) :
    (pushforward g).map ((pushforward f₁).map α) ≫
        (pushforward g).map ((pushforwardCongr hf).hom.app N) ≫
        (pushforwardComp f₂ g).hom.app N ≫ (pushforwardCongr hh₂).hom.app N =
      (pushforwardComp f₁ g).hom.app M ≫ (pushforwardCongr hh₁).hom.app M ≫
        (pushforward h₁).map α ≫ (pushforwardCongr hh).hom.app N := by
  subst hf hh₁ hh₂
  have hid (P : X.Modules) {W : Scheme.{0}} (k : X ⟶ W) :
      (pushforwardCongr (rfl : k = k)).hom.app P = 𝟙 _ := by
    apply Scheme.Modules.hom_ext; intro U
    simp only [Scheme.Modules.pushforwardCongr_hom_app_app, Scheme.Modules.Hom.id_app]
    exact P.presheaf.map_id _
  rw [hid N f₁, hid N (f₁ ≫ g), hid M (f₁ ≫ g), (pushforward g).map_id, Category.id_comp,
    Category.comp_id, Category.comp_id, Category.id_comp]
  exact ((pushforwardComp f₁ g).hom.naturality α).symm

private lemma tildeRestrictScalarsIsoPushforward_lsmul {A O : Type} [CommRing A] [CommRing O]
    {f₁ f₂ : A →+* O} (hf : f₁ = f₂) (ε : O) :
    let m : (ModuleCat.restrictScalars f₁).obj (ModuleCat.of O O) ⟶
        (ModuleCat.restrictScalars f₂).obj (ModuleCat.of O O) :=
      ModuleCat.ofHom (X := (ModuleCat.restrictScalars f₁).obj (ModuleCat.of O O))
        (Y := (ModuleCat.restrictScalars f₂).obj (ModuleCat.of O O))
        { toFun := fun (x : O) ↦ ε * x
          map_add' := fun (x y : O) ↦ mul_add ε x y
          map_smul' := fun a (x : O) ↦ by
            change ε * (f₁ a * x) = f₂ a * (ε * x)
            rw [hf]; ring }
    tilde.map m ≫ (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom f₂) (ModuleCat.of O O)).hom =
      (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom f₁) (ModuleCat.of O O)).hom ≫
        (pushforward (Spec.map (CommRingCat.ofHom f₁))).map
          (tilde.map (R := .of O) (ModuleCat.ofHom (LinearMap.lsmul O O ε))) ≫
        (pushforwardCongr (congrArg (fun f : A →+* O ↦ Spec.map (CommRingCat.ofHom f)) hf)).hom.app
          (tilde (R := .of O) (ModuleCat.of O O)) := by
  subst hf
  have hid : (pushforwardCongr (rfl : Spec.map (CommRingCat.ofHom f₁) =
      Spec.map (CommRingCat.ofHom f₁))).hom.app (tilde (R := .of O) (ModuleCat.of O O)) = 𝟙 _ := by
    apply Scheme.Modules.hom_ext; intro U
    simp only [Scheme.Modules.pushforwardCongr_hom_app_app, Scheme.Modules.Hom.id_app]
    exact (tilde (R := .of O) (ModuleCat.of O O)).presheaf.map_id _
  rw [hid, Category.comp_id]
  let m : (ModuleCat.restrictScalars f₁).obj (ModuleCat.of O O) ⟶
      (ModuleCat.restrictScalars f₁).obj (ModuleCat.of O O) :=
    ModuleCat.ofHom (X := (ModuleCat.restrictScalars f₁).obj (ModuleCat.of O O))
      (Y := (ModuleCat.restrictScalars f₁).obj (ModuleCat.of O O))
      { toFun := fun (x : O) ↦ ε * x
        map_add' := fun (x y : O) ↦ mul_add ε x y
        map_smul' := fun a (x : O) ↦ by
          change ε * (f₁ a * x) = f₁ a * (ε * x)
          ring }
  refine tilde_hom_ext fun x ↦ ?_
  have hL1 := tilde_map_val_app_toOpen (R := .of A) m ⊤ x
  have hL2 := tildeRestrictScalarsIsoPushforward_hom_toOpen (CommRingCat.ofHom f₁)
    (ModuleCat.of O O) (m x)
  have hR1 := tildeRestrictScalarsIsoPushforward_hom_toOpen (CommRingCat.ofHom f₁)
    (ModuleCat.of O O) x
  have hR2 := tilde_map_val_app_toOpen (R := .of O) (ModuleCat.ofHom (LinearMap.lsmul O O ε)) ⊤ x
  exact (congrArg _ hL1).trans (hL2.trans (hR2.symm.trans (congrArg _ hR1.symm)))

/-- Exact action of `cuspSkyscraperAction CB.iBdry_O (cuspBdryDiamondAction ...)` on the `c`-th
projection `cuspSkyscraperProj k CB c`. -/
theorem cuspSkyscraperProj_diamond {O : Type} [CommRing O] {Y_O : Scheme.{0}}
    {s_O : Y_O ⟶ Spec (.of O)} {p : ℕ} (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰}
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec)
    (hsec_dia : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
      (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
      (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
      sec ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ = sec ⟨mkAdelicCusp 𝔫 g, hg⟩)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫) :
    letI := cuspBdryModule k CB.σ_O
    (cuspSkyscraperAction CB.iBdry_O (cuspBdryDiamondAction k CB.σ_O CB.hσ_O_dia)
        (rayClassMk (narrowRayModulus 𝔫) 𝔞)).asHom ≫ cuspSkyscraperProj k CB c =
      cuspSkyscraperProj k CB (cuspDiaAct p 𝔞 c) ≫
        cuspFactorSmul sec (cuspDiaAct p 𝔞 c) (cuspDiaBorelSign p k 𝔞 c) ≫
        (pushforwardCongr (sec_cuspDiaAct hsec_dia 𝔞 c)).hom.app
          (tilde (R := .of O) (ModuleCat.of O O)) := by
  let _ := cuspBdryModule k CB.σ_O
  have hsec_eq : sec (cuspDiaAct p 𝔞 c) = sec c := sec_cuspDiaAct hsec_dia 𝔞 c
  have hev_eq : bdryEvalHom CB (cuspDiaAct p 𝔞 c) = bdryEvalHom CB c := by
    ext a
    have hg : mkAdelicCusp 𝔫 c.1.out ∈ CuspPUnram p 𝔫 := by rw [mkAdelicCusp_out_eq]; exact c.2
    have h1 := CB.hσ_O_dia a 𝔞 c.1.out hg (cuspDiaAct p 𝔞 c).2
    rwa [show (⟨mkAdelicCusp 𝔫 c.1.out, hg⟩ : CuspPUnramFin p 𝔫) = c from
      Subtype.ext (mkAdelicCusp_out_eq c)] at h1
  let c' := cuspDiaAct p 𝔞 c
  let ε : O := cuspDiaBorelSign p k 𝔞 c
  let m_eq : cuspCoordMod CB c' ⟶ cuspCoordMod CB c :=
    ModuleCat.ofHom (X := cuspCoordMod CB c') (Y := cuspCoordMod CB c)
      { toFun := fun (x : O) ↦ ε * x
        map_add' := fun (x y : O) ↦ mul_add ε x y
        map_smul' := fun a (x : O) ↦ by
          change ε * (bdryEvalHom CB c' a * x) = bdryEvalHom CB c a * (ε * x)
          rw [hev_eq]; ring }
  have hmod : ModuleCat.ofHom (cuspBdryDiamondAction k CB.σ_O CB.hσ_O_dia
        (rayClassMk (narrowRayModulus 𝔫) 𝔞)) ≫ cuspCoordProjMod k CB c =
      cuspCoordProjMod k CB c' ≫ m_eq :=
    ModuleCat.hom_ext <| LinearMap.ext fun φ ↦ cuspDia_eval_out k 𝔞 c φ
  have hcomm_iso : (pushforward CB.iBdry_O).map (tilde.map m_eq) ≫ (cuspFactorIso CB c).hom =
      (cuspFactorIso CB c').hom ≫ cuspFactorSmul sec c' ε ≫
        (pushforwardCongr hsec_eq).hom.app (tilde (R := .of O) (ModuleCat.of O O)) := by
    have hspec_eq : Spec.map (CommRingCat.ofHom (bdryEvalHom CB c')) =
        Spec.map (CommRingCat.ofHom (bdryEvalHom CB c)) :=
      congrArg (fun f : CB.A_O →+* O ↦ Spec.map (CommRingCat.ofHom f)) hev_eq
    have h1 := tildeRestrictScalarsIsoPushforward_lsmul hev_eq ε
    simp only [cuspFactorIso, Iso.trans_hom, Functor.mapIso_hom, cuspFactorSmul]
    rw [← Category.assoc, ← Category.assoc, ← (pushforward CB.iBdry_O).map_comp, h1,
      (pushforward CB.iBdry_O).map_comp, (pushforward CB.iBdry_O).map_comp]
    simp only [Category.assoc]
    exact congrArg _ (pushforward_congr_comp_comm hspec_eq CB.iBdry_O (CB.hsec_factor c')
      (CB.hsec_factor c) hsec_eq (tilde.map (R := .of O) (ModuleCat.ofHom (LinearMap.lsmul O O ε))))
  dsimp only [cuspSkyscraperSheaf, cuspSkyscraperProj, cuspSkyscraperAction, pushforwardAction,
    tildeAction]
  have htilde : tilde.map (R := .of CB.A_O) (ModuleCat.ofHom (cuspBdryDiamondAction k CB.σ_O CB.hσ_O_dia
        (rayClassMk (narrowRayModulus 𝔫) 𝔞))) ≫ tilde.map (R := .of CB.A_O) (cuspCoordProjMod k CB c) =
      tilde.map (R := .of CB.A_O) (cuspCoordProjMod k CB c') ≫ tilde.map (R := .of CB.A_O) m_eq := by
    refine tilde_hom_ext fun x ↦ ?_
    change ((tilde.map (R := .of CB.A_O) (cuspCoordProjMod k CB c)).val.app (.op ⊤))
        (((tilde.map (R := .of CB.A_O) (ModuleCat.ofHom _)).val.app (.op ⊤))
          (tilde.toOpen _ ⊤ x)) =
      ((tilde.map (R := .of CB.A_O) m_eq).val.app (.op ⊤))
        (((tilde.map (R := .of CB.A_O) (cuspCoordProjMod k CB c')).val.app (.op ⊤))
          (tilde.toOpen _ ⊤ x))
    rw [tilde_map_val_app_toOpen, tilde_map_val_app_toOpen, tilde_map_val_app_toOpen,
      tilde_map_val_app_toOpen]
    exact congrArg (tilde.toOpen (R := .of CB.A_O) (cuspCoordMod CB c) ⊤)
      (ConcreteCategory.congr_hom hmod x)
  change (pushforward CB.iBdry_O).map (tilde.map (ModuleCat.ofHom _)) ≫
      ((pushforward CB.iBdry_O).map (tilde.map (cuspCoordProjMod k CB c)) ≫
        (cuspFactorIso CB c).hom) = _
  rw [← Category.assoc, ← (pushforward CB.iBdry_O).map_comp, htilde,
    (pushforward CB.iBdry_O).map_comp, Category.assoc, hcomm_iso, Category.assoc]

end CuspSkyscraperFan

end Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
