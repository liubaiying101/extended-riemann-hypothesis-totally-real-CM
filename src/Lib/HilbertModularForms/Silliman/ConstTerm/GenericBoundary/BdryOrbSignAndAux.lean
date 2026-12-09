module

public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.TateAndAnalyticGlue
public import Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary.BdryLocalEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary.PullbackTrivAlong
public import Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary.TateLocalEval
import Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary.LocalTrivTensor
import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.ClosedPointEval

/-!
# Boundary Trivialization Renormalization Helpers (`BdryOrbSignAndAux`)

Defines the Borel sign `repOutBorelSign`, basic-open evaluation helpers, and the `G_dia`-invariant
boundary renormalization unit `wTriv_of_formalGlue` used by `BdryOrbCore` and `BdryOrbRenorm`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing IsLocalRing MonoidalCategory NumberField Opposite TauCeti
  TauCeti.AlgebraicGeometry TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
open Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
open Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary

section RepOutBorelSign

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

theorem mkAdelicCusp_out_eq_rep (pkg : PrimeToPCuspPackage F p 𝔫)
    (q_orb : Quotient (cuspDiaSetoid p 𝔫)) :
    mkAdelicCusp 𝔫 (Quotient.out q_orb).1.out =
      mkAdelicCusp 𝔫 (cuspRepToGL pkg.P' (pkg.rep q_orb)) :=
  (Quotient.out_eq (Quotient.out q_orb).1).trans (pkg.hrep_cusp q_orb).symm

omit [NumberField.IsTotallyReal F] in
theorem borelSign_mul_self (k : ℤ) (O : Type*) [Ring O] (b : GL (Fin 2) F) :
    borelSign k O b * borelSign k O b = 1 := by
  classical
  unfold borelSign
  split_ifs <;> simp

omit [NumberField.IsTotallyReal F] in
private lemma borelSign_odd_eq_one {k : ℤ} (hk : ¬ Even k) (O : Type*) [Ring O]
    (b : GL (Fin 2) F) : borelSign k O b = borelSign 1 O b := by
  have h1 : ¬ Even (1 : ℤ) := by decide
  simp [borelSign, hk, h1]

/-- Self-inverse Borel sign unit in `Oˣ` relating `(Quotient.out q_orb).1.out` and
`cuspRepToGL pkg.P' (pkg.rep q_orb)` for any odd-weight element of `C_pkSpace p k 𝔫 O`. -/
def repOutBorelSign (pkg : PrimeToPCuspPackage F p 𝔫) (O : Type) [CommRing O]
    (q_orb : Quotient (cuspDiaSetoid p 𝔫)) : Oˣ :=
  let b := (Quotient.exact (mkAdelicCusp_out_eq_rep pkg q_orb)).choose
  ⟨borelSign 1 O b, borelSign 1 O b, borelSign_mul_self 1 O b, borelSign_mul_self 1 O b⟩

theorem repOutBorelSign_mul_self (pkg : PrimeToPCuspPackage F p 𝔫) (O : Type) [CommRing O]
    (q_orb : Quotient (cuspDiaSetoid p 𝔫)) :
    (repOutBorelSign pkg O q_orb : O) * (repOutBorelSign pkg O q_orb : O) = 1 :=
  (repOutBorelSign pkg O q_orb).val_inv

theorem C_pkSpace_eval_cuspRepToGL (pkg : PrimeToPCuspPackage F p 𝔫) {k : ℤ} (hk : ¬ Even k)
    {O : Type} [CommRing O] (q_orb : Quotient (cuspDiaSetoid p 𝔫)) (φ : C_pkSpace p k 𝔫 O) :
    φ.1 (cuspRepToGL pkg.P' (pkg.rep q_orb)) =
      (repOutBorelSign pkg O q_orb : O) * φ.1 (Quotient.out q_orb).1.out := by
  obtain ⟨hb, u, hu, hgu⟩ := (Quotient.exact (mkAdelicCusp_out_eq_rep pkg q_orb)).choose_spec
  conv_lhs => rw [hgu]
  rw [φ.2.2.1 _ u hu, φ.2.2.2 _ _ hb, borelSign_odd_eq_one hk O]
  rfl

end RepOutBorelSign

section BasicOpenEvalAux

theorem sec_res_app_eq_sectionAffineRingHom {Y : Scheme.{0}} {O : Type} [CommRing O]
    (sec : Spec (.of O) ⟶ Y) {V : Y.Opens} (hV : IsAffineOpen V)
    (hsecV : Set.range sec.base ⊆ (V : Set Y)) (hpreV : (⊤ : (Spec (.of O)).Opens) ≤ sec ⁻¹ᵁ V)
    (a : Γ(Y, V)) :
    (Spec (.of O)).presheaf.map (homOfLE hpreV).op (sec.app V a) =
      (Scheme.ΓSpecIso (.of O)).inv (sectionAffineRingHom sec hV hsecV a) := by
  let φ := sectionAffineRingHom sec hV hsecV
  let f : Spec (.of O) ⟶ Spec (.of Γ(Y, V)) := Spec.map (CommRingCat.ofHom φ)
  have hfac : f ≫ hV.fromSpec = sec := specMap_sectionAffineRingHom sec hV hsecV
  have hcongr : ∀ {s₁ s₂ : Spec (.of O) ⟶ Y} (_hs : s₁ = s₂)
      (hp₁ : (⊤ : (Spec (.of O)).Opens) ≤ s₁ ⁻¹ᵁ V)
      (hp₂ : (⊤ : (Spec (.of O)).Opens) ≤ s₂ ⁻¹ᵁ V),
      (Spec (.of O)).presheaf.map (homOfLE hp₂).op (s₂.app V a) =
        (Spec (.of O)).presheaf.map (homOfLE hp₁).op (s₁.app V a) := by
    rintro _ _ rfl _ _; rfl
  have hp1 : (⊤ : (Spec (.of O)).Opens) ≤ (f ≫ hV.fromSpec) ⁻¹ᵁ V := by
    rw [hfac]; exact hpreV
  rw [hcongr hfac hp1 hpreV]
  have happ : (f ≫ hV.fromSpec).app V a =
      (Spec (.of O)).presheaf.map (eqToHom (Scheme.Hom.comp_preimage f hV.fromSpec V)).op
        (f.app (hV.fromSpec ⁻¹ᵁ V) (hV.fromSpec.app V a)) :=
    ConcreteCategory.congr_hom (Scheme.Hom.comp_app f hV.fromSpec V) a
  have htop : f.appTop ((Scheme.ΓSpecIso Γ(Y, V)).inv a) =
      (Scheme.ΓSpecIso (.of O)).inv (φ a) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)) a).symm
  have h2 : f.app (hV.fromSpec ⁻¹ᵁ V) (hV.fromSpec.app V a) =
      (Spec (.of O)).presheaf.map
        ((TopologicalSpace.Opens.map f.base).map (eqToHom hV.fromSpec_preimage_self)).op
        ((Scheme.ΓSpecIso (.of O)).inv (φ a)) := by
    have hnat := ConcreteCategory.congr_hom (f.naturality (eqToHom hV.fromSpec_preimage_self).op)
      ((Scheme.ΓSpecIso Γ(Y, V)).inv a)
    rw [hV.fromSpec_app_self, ← htop]
    exact hnat.symm
  let x0 : (Spec (.of O)).presheaf.obj (op ((TopologicalSpace.Opens.map f.base).obj ⊤)) :=
    (Scheme.ΓSpecIso (.of O)).inv (φ a)
  let m1 : op ((TopologicalSpace.Opens.map f.base).obj ⊤) ⟶
      op (f ⁻¹ᵁ (hV.fromSpec ⁻¹ᵁ V)) :=
    ((TopologicalSpace.Opens.map f.base).map (eqToHom hV.fromSpec_preimage_self)).op
  let m2 : op (f ⁻¹ᵁ (hV.fromSpec ⁻¹ᵁ V)) ⟶ op ((f ≫ hV.fromSpec) ⁻¹ᵁ V) :=
    (eqToHom (Scheme.Hom.comp_preimage f hV.fromSpec V)).op
  let m3 : op ((f ≫ hV.fromSpec) ⁻¹ᵁ V) ⟶ op (⊤ : (Spec (.of O)).Opens) :=
    (homOfLE hp1).op
  have h2' : f.app (hV.fromSpec ⁻¹ᵁ V) (hV.fromSpec.app V a) =
      (Spec (.of O)).presheaf.map m1 x0 := h2
  have hchain : (Spec (.of O)).presheaf.map m3 ((f ≫ hV.fromSpec).app V a) =
      (Spec (.of O)).presheaf.map (m1 ≫ m2 ≫ m3) x0 := by
    rw [happ, h2']
    change (Spec (.of O)).presheaf.map m3
      ((Spec (.of O)).presheaf.map m2 ((Spec (.of O)).presheaf.map m1 x0)) = _
    rw [← (Spec (.of O)).presheaf.map_comp_apply, ← (Spec (.of O)).presheaf.map_comp_apply]
  have hid : (Spec (.of O)).presheaf.map (m1 ≫ m2 ≫ m3) x0 =
      (Scheme.ΓSpecIso (.of O)).inv (φ a) := by
    have heq : (m1 ≫ m2 ≫ m3 : op (⊤ : (Spec (.of O)).Opens) ⟶ op ⊤) = 𝟙 _ :=
      Subsingleton.elim _ _
    exact (congrArg (fun g : op (⊤ : (Spec (.of O)).Opens) ⟶ op ⊤ ↦
      (Spec (.of O)).presheaf.map g ((Scheme.ΓSpecIso (.of O)).inv (φ a))) heq).trans
      (by rw [(Spec (.of O)).presheaf.map_id, ConcreteCategory.id_apply])
  exact hchain.trans hid

theorem isUnit_sectionAffineRingHom_of_mem_basicOpen {Y : Scheme.{0}} {O : Type}
    [CommRing O] [IsLocalRing O] (sec : Spec (.of O) ⟶ Y) {V : Y.Opens} (hV : IsAffineOpen V)
    (hsecV : Set.range sec.base ⊆ (V : Set Y)) (a : Γ(Y, V))
    (hmem : sec (closedPoint O) ∈ Y.basicOpen a) :
    IsUnit (sectionAffineRingHom sec hV hsecV a) := by
  let cp : Spec (.of O) := closedPoint O
  have hcpV : sec cp ∈ V := hsecV ⟨cp, rfl⟩
  have hpreV : (⊤ : (Spec (.of O)).Opens) ≤ sec ⁻¹ᵁ V := fun z _ ↦ hsecV ⟨z, rfl⟩
  have hu1 : IsUnit (Y.presheaf.germ V (sec cp) hcpV a) := (Y.mem_basicOpen a (sec cp) hcpV).mp hmem
  have hu2 : IsUnit ((Spec (.of O)).presheaf.germ (sec ⁻¹ᵁ V) cp hcpV (sec.app V a)) := by
    rw [← Scheme.Hom.germ_stalkMap_apply sec V cp hcpV a]
    exact hu1.map (sec.stalkMap cp).hom
  have hu3 : IsUnit ((Spec (.of O)).presheaf.germ ⊤ cp trivial
      ((Scheme.ΓSpecIso (.of O)).inv (sectionAffineRingHom sec hV hsecV a))) := by
    rw [← sec_res_app_eq_sectionAffineRingHom sec hV hsecV hpreV a,
      (Spec (.of O)).presheaf.germ_res_apply (homOfLE hpreV) cp trivial]
    exact hu2
  have hu4 := hu3.map (closedPointStalkEval O)
  rwa [closedPointStalkEval_algebraMap] at hu4

theorem pullbackPowUnitIso_eqToIso_triv {Z U' : Scheme.{0}} {ω : InvertibleSheaf U'}
    {ι₁ ι₂ : Z ⟶ U'} (h : ι₁ = ι₂)
    (triv₁ : (InvertibleSheaf.pullback ι₁).obj ω ≅ InvertibleSheaf.trivial Z) (k : ℕ) :
    (pullbackPowUnitIso ι₂
        (eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj ω) h.symm) ≪≫ triv₁) k).hom =
      (pullbackCongr h.symm).hom.app (TauCeti.tensorPow ω k).obj ≫
        (pullbackPowUnitIso ι₁ triv₁ k).hom := by
  subst h
  have hr : (pullbackCongr (rfl : ι₁ = ι₁)).hom.app (TauCeti.tensorPow ω k).obj = 𝟙 _ := by
    simp [pullbackCongr]
  rw [hr, Category.id_comp, eqToIso_refl, Iso.refl_trans]

theorem pullHodgeSection_res {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (H : S7HodgeSheafOData L Q)
    (r : Fin H.m) {V' V : (quotient L.σY').Opens} (hle : V' ≤ V) (t₀ : Γ(H.ℰ_O r, V)) :
    let π := projection L.σY' Q.hσ
    pullHodgeSection H r V' ((H.ℰ_O r).presheaf.map (homOfLE hle).op t₀) =
      (TauCeti.tensorPow H.ω (2 * r.1 + 1)).obj.presheaf.map
        (homOfLE (fun _ hx ↦ hle hx : H.U'.ι ⁻¹ᵁ (π ⁻¹ᵁ V') ≤ H.U'.ι ⁻¹ᵁ (π ⁻¹ᵁ V))).op
        (pullHodgeSection H r V t₀) := by
  let π := projection L.σY' Q.hσ
  let ℳ := (TauCeti.tensorPow H.ω (2 * r.1 + 1)).obj
  let y := (hodgePushforwardCompIso H (2 * r.1 + 1)).hom.app V ((H.ℰ_O_incl r).app V t₀)
  let eV : op ((H.U'.ι ≫ π) ⁻¹ᵁ V) ⟶ op (H.U'.ι ⁻¹ᵁ (π ⁻¹ᵁ V)) :=
    (eqToHom (Scheme.Hom.comp_preimage H.U'.ι π V)).op
  let eV' : op ((H.U'.ι ≫ π) ⁻¹ᵁ V') ⟶ op (H.U'.ι ⁻¹ᵁ (π ⁻¹ᵁ V')) :=
    (eqToHom (Scheme.Hom.comp_preimage H.U'.ι π V')).op
  let r1 : op ((H.U'.ι ≫ π) ⁻¹ᵁ V) ⟶ op ((H.U'.ι ≫ π) ⁻¹ᵁ V') :=
    ((TopologicalSpace.Opens.map (H.U'.ι ≫ π).base).map (homOfLE hle)).op
  let r2 : op (H.U'.ι ⁻¹ᵁ (π ⁻¹ᵁ V)) ⟶ op (H.U'.ι ⁻¹ᵁ (π ⁻¹ᵁ V')) :=
    (homOfLE (fun _ hx ↦ hle hx : H.U'.ι ⁻¹ᵁ (π ⁻¹ᵁ V') ≤ H.U'.ι ⁻¹ᵁ (π ⁻¹ᵁ V))).op
  have hn1 := PresheafOfModules.naturality_apply (H.ℰ_O_incl r).val (homOfLE hle).op t₀
  have hn2 := PresheafOfModules.naturality_apply (hodgePushforwardCompIso H (2 * r.1 + 1)).hom.val
    (homOfLE hle).op ((H.ℰ_O_incl r).app V t₀)
  have hmid : (hodgePushforwardCompIso H (2 * r.1 + 1)).hom.app V'
      ((H.ℰ_O_incl r).app V' ((H.ℰ_O r).presheaf.map (homOfLE hle).op t₀)) =
      ℳ.presheaf.map r1 y :=
    (congrArg ((hodgePushforwardCompIso H (2 * r.1 + 1)).hom.app V') hn1).trans hn2
  have hlhs : pullHodgeSection H r V' ((H.ℰ_O r).presheaf.map (homOfLE hle).op t₀) =
      ℳ.presheaf.map (r1 ≫ eV') y :=
    (congrArg (ℳ.presheaf.map eV') hmid).trans (ℳ.presheaf.map_comp_apply r1 eV' y).symm
  have hrhs : ℳ.presheaf.map r2 (pullHodgeSection H r V t₀) =
      ℳ.presheaf.map (eV ≫ r2) y :=
    (ℳ.presheaf.map_comp_apply eV r2 y).symm
  have hsq : r1 ≫ eV' = eV ≫ r2 := Subsingleton.elim _ _
  exact hlhs.trans ((congrArg (fun g ↦ ℳ.presheaf.map g y) hsq).trans hrhs.symm)

end BasicOpenEvalAux

section BdryOrbRenorm

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  {hg : 2 ≤ Module.finrank ℚ F}
  {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
  [IsLocallyNoetherian (levelCoverTrue U 𝔫).Y']
  {H_lin : TrueCoverHodgeLinInput U.G 𝔫} {pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin}
  {OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q}
  {hL_ne : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).L ≠ ⊥}
  {hU_fin : ∀ c : CuspPUnramFin p 𝔫, (OC.chart c).U.FiniteIndex}
  {B_true : ∀ c : CuspPUnramFin p 𝔫, CompletedStalkHFracBundle (OC.chart c)}

def chosenBasicOpenTriv (OC : TrueOrbitCuspChartInput U 𝔫 pkgHT.Q)
    (c : CuspPUnramFin p 𝔫) :
    Σ' a : Γ(quotient (levelCoverTrue U 𝔫).σY', cuspOrbitV U 𝔫 pkgHT.Q OC ⟦c⟧),
      OC.toMultiCuspTateModel.sec c (closedPoint (levelCoverTrue U 𝔫).E.O') ∈
        (quotient (levelCoverTrue U 𝔫).σY').basicOpen a ∧
      Nonempty ((InvertibleSheaf.pullback ((quotient (levelCoverTrue U 𝔫).σY').basicOpen a).ι).obj
          pkgHT.Q.toPow.toQuot.ℒ_even ≅
        InvertibleSheaf.trivial _) :=
  let hmem := range_sec_subset_cuspOrbitV U 𝔫 pkgHT.Q OC c
    ⟨closedPoint (levelCoverTrue U 𝔫).E.O', rfl⟩
  let ex := exists_basicOpen_trivialization pkgHT.Q.toPow.toQuot.ℒ_even
    (isAffineOpen_cuspOrbitV U 𝔫 pkgHT.Q OC ⟦c⟧) hmem
  ⟨ex.choose, ex.choose_spec⟩

theorem trivHodge_ι_eq_puncturedClosedMor
    (OPT : S7OptionCBridgeData hg U 𝔫 H_lin pkgHT OC hL_ne hU_fin B_true)
    (c : CuspPUnramFin p 𝔫) :
    let _ := hU_fin c
    ((toTrueFormalTateTrivInput OPT).trivHodge c).ι =
      (B_true c).puncturedClosedMor hg (hL_ne c) (levelCoverTrueAbelianOpen U 𝔫)
        (OPT.hbdry_c c) :=
  rfl

theorem range_trivHodge_proj_subset
    (OPT : S7OptionCBridgeData hg U 𝔫 H_lin pkgHT OC hL_ne hU_fin B_true)
    (c : CuspPUnramFin p 𝔫) {V' : (quotient (levelCoverTrue U 𝔫).σY').Opens}
    (hc : OC.toMultiCuspTateModel.sec c (closedPoint (levelCoverTrue U 𝔫).E.O') ∈ V') :
    Set.range (((toTrueFormalTateTrivInput OPT).trivHodge c).ι ≫
        hodgeOpenProj (toTrueFormalTateTrivInput OPT).hodge).base ⊆ (V' : Set _) := by
  let _ := hU_fin c
  let π := projection (levelCoverTrue U 𝔫).σY' pkgHT.Q.toPow.toQuot.hσ
  have hcW : (OC.chart c).c ∈ π ⁻¹ᵁ V' := by
    change π ((OC.chart c).c) ∈ V'
    rw [← (OC.chart c).section_closedPoint]
    exact hc
  rintro _ ⟨z, rfl⟩
  have hι : (show (formalPuncturedCusp (OC.chart c).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme ⟶
      (levelCoverTrueAbelianOpen U 𝔫).toScheme from
      ((toTrueFormalTateTrivInput OPT).trivHodge c).ι) =
      (B_true c).puncturedClosedMor hg (hL_ne c) (levelCoverTrueAbelianOpen U 𝔫)
        (OPT.hbdry_c c) := trivHodge_ι_eq_puncturedClosedMor OPT c
  have hcomp := (B_true c).puncturedClosedMor_comp hg (hL_ne c)
    (levelCoverTrueAbelianOpen U 𝔫) (OPT.hbdry_c c)
  let R : Type := (levelCoverTrue U 𝔫).Y'.presheaf.stalk (OC.chart c).c
  let φ_cl : R →+* (OC.chart c).T :=
    (B_true c).e_cl.toRingHom.comp (algebraMap R (AdicCompletion (maximalIdeal R) R))
  have hz : (levelCoverTrueAbelianOpen U 𝔫).ι
      (((toTrueFormalTateTrivInput OPT).trivHodge c).ι z) =
      ((formalPuncturedCusp (OC.chart c).T _).ι ≫
        Spec.map (CommRingCat.ofHom φ_cl) ≫
        (levelCoverTrue U 𝔫).Y'.fromSpecStalk (OC.chart c).c) z :=
    (congrArg (fun f : (formalPuncturedCusp (OC.chart c).T _).toScheme ⟶
        (levelCoverTrueAbelianOpen U 𝔫).toScheme ↦
      (levelCoverTrueAbelianOpen U 𝔫).ι (f z)) hι).trans
      (congrArg (fun f : (formalPuncturedCusp (OC.chart c).T _).toScheme ⟶
        (levelCoverTrue U 𝔫).Y' ↦ f z) hcomp)
  have hmem : ((formalPuncturedCusp (OC.chart c).T _).ι ≫
      Spec.map (CommRingCat.ofHom φ_cl) ≫
      (levelCoverTrue U 𝔫).Y'.fromSpecStalk (OC.chart c).c) z ∈ (π ⁻¹ᵁ V' : Set _) :=
    range_adicCompletion_fromSpecStalk_subset (OC.chart c).c (π ⁻¹ᵁ V') hcW (OC.chart c).T
      (B_true c).e_cl (formalPuncturedCusp _ _).ι ⟨z, rfl⟩
  change (levelCoverTrueAbelianOpen U 𝔫).ι
    (((toTrueFormalTateTrivInput OPT).trivHodge c).ι z) ∈ (π ⁻¹ᵁ V' : Set _)
  exact hz.symm ▸ hmem

def bdryLocalTrivUnit {O : Type} [CommRing O] {Y : Scheme.{0}}
    {s_O : Y ⟶ Spec (.of O)} {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec) {ℒ : InvertibleSheaf Y}
    (htriv : (InvertibleSheaf.pullback CB.iBdry_O).obj ℒ ≅ InvertibleSheaf.trivial _)
    (c : CuspPUnramFin p 𝔫) (V' : Y.Opens)
    (hsecV' : Set.range (sec c).base ⊆ (V' : Set Y))
    (eV' : (InvertibleSheaf.pullback V'.ι).obj ℒ ≅ InvertibleSheaf.trivial V'.toScheme) : Oˣ :=
  let g_c : Spec (.of O) ⟶ Spec (.of CB.A_O) := Spec.map (CommRingCat.ofHom (bdryEvalHom CB c))
  let e_bdry := pullbackTrivAlong g_c CB.iBdry_O (sec c) (CB.hsec_factor c) htriv
  let secV' : Spec (.of O) ⟶ V'.toScheme :=
    IsOpenImmersion.lift V'.ι (sec c) (by rwa [Scheme.Opens.range_ι])
  let e_V' := pullbackTrivAlong secV' V'.ι (sec c) (IsOpenImmersion.lift_fac _ _ _) eV'
  Units.map (Scheme.ΓSpecIso (.of O)).hom.hom.toMonoidHom (trivAutUnit (e_V'.symm ≪≫ e_bdry))

def formalLocalTrivUnit {Z Y : Scheme.{0}} (f : Z ⟶ Y) (V' : Y.Opens)
    (hf : Set.range f.base ⊆ (V' : Set Y)) {ℒ : InvertibleSheaf Y}
    (eV' : (InvertibleSheaf.pullback V'.ι).obj ℒ ≅ InvertibleSheaf.trivial V'.toScheme)
    (e_f : (InvertibleSheaf.pullback f).obj ℒ ≅ InvertibleSheaf.trivial Z) : Γ(Z, ⊤)ˣ :=
  let gV' : Z ⟶ V'.toScheme := IsOpenImmersion.lift V'.ι f (by rwa [Scheme.Opens.range_ι])
  let e_form_V' := pullbackTrivAlong gV' V'.ι f (IsOpenImmersion.lift_fac _ _ _) eV'
  trivAutUnit (e_form_V'.symm ≪≫ e_f)

/-- Per-orbit renormalization unit comparing `htriv_bdry_any` with `TT.trivℒEven` at
`c₀ := Quotient.out q_orb`. -/
def wTrivOrb_of_formalGlue
    (OPT : S7OptionCBridgeData hg U 𝔫 H_lin pkgHT OC hL_ne hU_fin B_true)
    (q_orb : Quotient (cuspDiaSetoid p 𝔫)) : (levelCoverTrue U 𝔫).E.O'ˣ :=
  let c₀ : CuspPUnramFin p 𝔫 := Quotient.out q_orb
  let TT := toTrueFormalTateTrivInput OPT
  let CB := trueClosedBoundary U 𝔫 OC.toS7OrbitCuspChartData
  let ch := chosenBasicOpenTriv OC c₀
  let V' : (quotient (levelCoverTrue U 𝔫).σY').Opens :=
    (quotient (levelCoverTrue U 𝔫).σY').basicOpen ch.1
  let eV' := ch.2.2.some
  have hsecV' : Set.range (OC.toMultiCuspTateModel.sec c₀).base ⊆
      (V' : Set (quotient (levelCoverTrue U 𝔫).σY')) := fun _ ⟨z, hz⟩ ↦ hz ▸
    ((IsLocalRing.specializes_closedPoint z).map
      (OC.toMultiCuspTateModel.sec c₀).continuous).mem_open V'.isOpen ch.2.1
  let u_bdry : (levelCoverTrue U 𝔫).E.O'ˣ :=
    bdryLocalTrivUnit CB (htriv_bdry_any CB pkgHT.Q.toPow.toQuot.ℒ_even) c₀ V' hsecV' eV'
  let u_form := formalLocalTrivUnit ((TT.trivHodge c₀).ι ≫ hodgeOpenProj TT.hodge) V'
    (range_trivHodge_proj_subset OPT c₀ ch.2.1) eV' (TT.trivℒEven c₀)
  let _ : IsDomain (OC.chart c₀).T := isDomain_formalRingQ0Lat
  let _ : IsNoetherianRing (OC.chart c₀).T := TT.instNoethT c₀
  let _ : IsIntegrallyClosed (OC.chart c₀).T := TT.instICT c₀
  let u_T : (OC.chart c₀).Tˣ :=
    Units.map (formalPuncturedTopEquiv (OC.chart c₀).T
      (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')
      (TT.hcodim c₀)).toRingHom.toMonoidHom u_form
  let u_tate : (levelCoverTrue U 𝔫).E.O'ˣ :=
    Units.map (FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O').toMonoidHom u_T
  u_tate * u_bdry⁻¹

/-- `G_dia`-invariant boundary renormalization unit for `S7AnalyticGlueBridgeData.wTriv`. -/
def wTriv_of_formalGlue
    (OPT : S7OptionCBridgeData hg U 𝔫 H_lin pkgHT OC hL_ne hU_fin B_true)
    (c : CuspPUnramFin p 𝔫) : (levelCoverTrue U 𝔫).E.O'ˣ :=
  wTrivOrb_of_formalGlue OPT ⟦c⟧

/-- `G_dia`-invariance (`S7AnalyticGlueBridgeData.hwTriv`) of `wTriv_of_formalGlue`. -/
theorem hwTriv_of_formalGlue
    (OPT : S7OptionCBridgeData hg U 𝔫 H_lin pkgHT OC hL_ne hU_fin B_true)
    (c₁ c₂ : CuspPUnramFin p 𝔫) (hrel : (cuspDiaSetoid p 𝔫).r c₁ c₂) :
    wTriv_of_formalGlue OPT c₁ = wTriv_of_formalGlue OPT c₂ :=
  congrArg (wTrivOrb_of_formalGlue OPT) (Quotient.sound hrel)


end BdryOrbRenorm

end Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary
