module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.FiberTrivPow
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeWeightLiftO
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.QExpNorm
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Ring

/-!
# Complex Hodge Evaluation `evalHodgeSectionℂ` and `anOOfLift`

Parameterized over any `L : S7LevelCoverInput p F 𝔫`, `Q : S7QuotientProjModel L`,
`H : S7HodgeSheafOData L Q`, and `φO : L.E.O' →+* ℂ`:
1. `ComplexHodgeEvalData P L Q H φO`: bundles per-component `HodgePullbackFamily F`,
   morphisms `q c : (fam c).Y ⟶ H.U'` over `Spec (.of φO)`, weight-1 Hodge identifications `eω c`,
   and weight-1 fiber equivariance (`hgamma₁`, `hdia₁`).
2. `evalHodgeRaw` & `evalHodgeSectionℂ`: `(2πi)^{-kg}`-normalized complex evaluation of global
   sections of `H.ω^{⊗ k}` on `H.U'`, proving additivity, `φO`-semilinearity, holomorphicity,
   `Gamma P 𝔫 c`-invariance on `H₁`-invariant sections, and `diamond 𝔫 𝔞`-equivariance.
3. `anOOfLift`: composes `evalHodgeSectionℂ` with `liftSectionToHodgePowO`, proving
   `anO_add`, `anO_smul`, `anO_holo`, `anO_gamma`, and `anO_dia` unconditionally.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Limits MonoidalCategory NumberField
  NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
  {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}

/-- Complex uniformisation + weight-1 fiber equivariance data on `H.U'` over `φO : L.E.O' →+* ℂ`,
cleanly abstract over `L`, `Q`, and `H` (compatible with any true level cover). -/
structure ComplexHodgeEvalData (P : PolarizationData F) (L : S7LevelCoverInput p F 𝔫)
    (Q : S7QuotientProjModel L) (H : S7HodgeSheafOData L Q) (φO : L.E.O' →+* ℂ) : Type 2 where
  fam : NarrowClassGroup F → HodgePullbackFamily F
  q : ∀ c : NarrowClassGroup F, (fam c).Y ⟶ H.U'.toScheme
  hq_over : ∀ c : NarrowClassGroup F,
    q c ≫ H.U'.ι ≫ L.sY' = (fam c).sY ≫ Spec.map (CommRingCat.ofHom φO)
  eω : ∀ c : NarrowClassGroup F,
    (InvertibleSheaf.pullback ((fam c).U.ι ≫ q c)).obj H.ω ≅
      (InvertibleSheaf.pullback (fam c).p_U).obj (globalHodgeLine (fam c).S (fam c).A (fam c).g)
  hgamma₁ : ∀ (c : NarrowClassGroup F) (γ : GL (Fin 2) F), γ ∈ Gamma P 𝔫 c →
    ∀ τ : HilbertHalfSpace F,
      ∃ (h : L.H₁)
        (hη : ((fam c).D.η (γ • τ) ≫ (fam c).U.ι ≫ q c) ≫
            (restrictAction L.σY' H.hU'_inv h.1⁻¹).asIso.hom =
          (fam c).D.η τ ≫ (fam c).U.ι ≫ q c),
        (InvertibleSheaf.pullbackComp ((fam c).D.η (γ • τ) ≫ (fam c).U.ι ≫ q c)
            (restrictAction L.σY' H.hU'_inv h.1⁻¹).asIso.hom).inv.app H.ω ≫
          (InvertibleSheaf.pullback ((fam c).D.η (γ • τ) ≫ (fam c).U.ι ≫ q c)).map
            (linωInvHom H.linω h.1) ≫
          (fiberTriv₁ H.ω (fam c) (q c) (eω c) (γ • τ)).hom =
        eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj H.ω) hη) ≫
          (fiberTriv₁ H.ω (fam c) (q c) (eω c) τ).hom ≫
          ObjectProperty.homMk
            ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
              (toSpecℂ ⊤ (automorphyFactor 1 γ τ)⁻¹))
  hdia₁ : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : NarrowClassGroup F),
    ∃ (c' : NarrowClassGroup F) (γ : GL (Fin 2) F) (u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
      γ ∈ GL2Plus F ∧ u ∈ K1 𝔫 ∧
      componentRep P c * scalarGL (primeToIdele 𝔫 𝔞) = diagEmb γ * componentRep P c' * u ∧
      ∀ τ : HilbertHalfSpace F,
        ∃ (g : L.G) (_hg : L.eDia (QuotientGroup.mk g) = rayClassMk (narrowRayModulus 𝔫) 𝔞)
          (hη : ((fam c).D.η τ ≫ (fam c).U.ι ≫ q c) ≫
              (restrictAction L.σY' H.hU'_inv g⁻¹).asIso.hom =
            (fam c').D.η (γ⁻¹ • τ) ≫ (fam c').U.ι ≫ q c'),
          (InvertibleSheaf.pullbackComp ((fam c).D.η τ ≫ (fam c).U.ι ≫ q c)
              (restrictAction L.σY' H.hU'_inv g⁻¹).asIso.hom).inv.app H.ω ≫
            (InvertibleSheaf.pullback ((fam c).D.η τ ≫ (fam c).U.ι ≫ q c)).map
              (linωInvHom H.linω g) ≫
            (fiberTriv₁ H.ω (fam c) (q c) (eω c) τ).hom =
          eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj H.ω) hη) ≫
            (fiberTriv₁ H.ω (fam c') (q c') (eω c') (γ⁻¹ • τ)).hom ≫
            ObjectProperty.homMk
              ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
                (toSpecℂ ⊤ (automorphyFactor 1 γ⁻¹ τ)))

section EvalHodgeSection

variable {H : S7HodgeSheafOData L Q} {φO : L.E.O' →+* ℂ}

/-- Raw complex Hodge-frame evaluation `Γ(H.ω^{⊗ k}, ⊤) → (Cl⁺(F) → ℍ^F → ℂ)` (prior to
`(2πi)^{-kg}` normalization). -/
def evalHodgeRaw (C : ComplexHodgeEvalData P L Q H φO) (k : ℕ)
    (s : Γ((TauCeti.tensorPow H.ω k).obj, ⊤)) (c : NarrowClassGroup F) :
    HilbertHalfSpace F → ℂ :=
  let famS := sectionFamilyOfPullback H.ω (C.fam c) (C.q c) (C.eω c) k
  letI : famS.fam.Y.Over (Spec (.of ℂ)) := ⟨(C.fam c).sY⟩
  letI : Module ℂ Γ(famS.ℒ.obj, ⊤) := Scheme.Modules.sectionsBaseModule ℂ famS.ℒ.obj ⊤
  (hodgeEval famS (fun _ _ ↦ rfl)
    ((C.q c).pullbackSections (TauCeti.tensorPow H.ω k).obj ⊤ s)).1

lemma evalHodgeRaw_holo (C : ComplexHodgeEvalData P L Q H φO) (k : ℕ)
    (s : Γ((TauCeti.tensorPow H.ω k).obj, ⊤)) (c : NarrowClassGroup F) :
    IsHolomorphic (evalHodgeRaw C k s c) := by
  let famS := sectionFamilyOfPullback H.ω (C.fam c) (C.q c) (C.eω c) k
  let _ : famS.fam.Y.Over (Spec (.of ℂ)) := ⟨(C.fam c).sY⟩
  let _ : Module ℂ Γ(famS.ℒ.obj, ⊤) := Scheme.Modules.sectionsBaseModule ℂ famS.ℒ.obj ⊤
  exact (hodgeEval famS (fun _ _ ↦ rfl)
    ((C.q c).pullbackSections (TauCeti.tensorPow H.ω k).obj ⊤ s)).2

lemma evalHodgeRaw_eq_evalViaTriv₁ (C : ComplexHodgeEvalData P L Q H φO) (k : ℕ)
    (s : Γ((TauCeti.tensorPow H.ω k).obj, ⊤)) (c : NarrowClassGroup F) (τ : HilbertHalfSpace F) :
    evalHodgeRaw C k s c τ =
      evalViaTriv₁ ((C.fam c).D.η τ ≫ (C.fam c).U.ι ≫ C.q c)
        (fiberTriv₁ H.ω (C.fam c) (C.q c) (C.eω c) τ) k s := by
  let famS := sectionFamilyOfPullback H.ω (C.fam c) (C.q c) (C.eω c) k
  let _ : famS.fam.Y.Over (Spec (.of ℂ)) := ⟨(C.fam c).sY⟩
  let _ : Module ℂ Γ(famS.ℒ.obj, ⊤) := Scheme.Modules.sectionsBaseModule ℂ famS.ℒ.obj ⊤
  exact hodgeEval_sectionFamilyOfPullback_apply H.ω (C.fam c) (C.q c) (C.eω c) k
    (fun _ _ ↦ rfl) s τ

lemma evalHodgeRaw_add (C : ComplexHodgeEvalData P L Q H φO) (k : ℕ)
    (s₁ s₂ : Γ((TauCeti.tensorPow H.ω k).obj, ⊤)) :
    evalHodgeRaw C k (s₁ + s₂) = evalHodgeRaw C k s₁ + evalHodgeRaw C k s₂ := by
  funext c τ
  let famS := sectionFamilyOfPullback H.ω (C.fam c) (C.q c) (C.eω c) k
  let _ : famS.fam.Y.Over (Spec (.of ℂ)) := ⟨(C.fam c).sY⟩
  let _ : Module ℂ Γ(famS.ℒ.obj, ⊤) := Scheme.Modules.sectionsBaseModule ℂ famS.ℒ.obj ⊤
  dsimp only [evalHodgeRaw, Pi.add_apply]
  have h1 : ((C.q c).pullbackSections (TauCeti.tensorPow H.ω k).obj ⊤ (s₁ + s₂) : Γ(famS.ℒ.obj, ⊤)) =
      (C.q c).pullbackSections (TauCeti.tensorPow H.ω k).obj ⊤ s₁ +
        (C.q c).pullbackSections (TauCeti.tensorPow H.ω k).obj ⊤ s₂ := map_add _ s₁ s₂
  exact congrArg (fun f : HolomorphicHalfSpaceRing F ↦ f.1 τ)
    ((congrArg (hodgeEval famS (fun _ _ ↦ rfl)) h1).trans (map_add _ _ _))

lemma evalHodgeRaw_smul (C : ComplexHodgeEvalData P L Q H φO) (k : ℕ) (a : L.E.O')
    (s : Γ((TauCeti.tensorPow H.ω k).obj, ⊤)) :
    letI : H.U'.toScheme.Over (Spec (.of L.E.O')) := ⟨H.U'.ι ≫ L.sY'⟩
    letI : Module L.E.O' Γ((TauCeti.tensorPow H.ω k).obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
    evalHodgeRaw C k (a • s) = φO a • evalHodgeRaw C k s := by
  let _ : H.U'.toScheme.Over (Spec (.of L.E.O')) := ⟨H.U'.ι ≫ L.sY'⟩
  let _ : Module L.E.O' Γ((TauCeti.tensorPow H.ω k).obj, ⊤) :=
    Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
  funext c τ
  let famS := sectionFamilyOfPullback H.ω (C.fam c) (C.q c) (C.eω c) k
  let _ : famS.fam.Y.Over (Spec (.of ℂ)) := ⟨(C.fam c).sY⟩
  let _ : Module ℂ Γ(famS.ℒ.obj, ⊤) := Scheme.Modules.sectionsBaseModule ℂ famS.ℒ.obj ⊤
  have happ : (C.q c).appTop.hom
        (((H.U'.toScheme.baseRingToStructurePresheaf L.E.O').app (op ⊤)).hom a) =
      ((famS.fam.Y.baseRingToStructurePresheaf ℂ).app (op ⊤)).hom (φO a) := by
    rw [Scheme.baseRingToStructurePresheaf_app_top, Scheme.baseRingToStructurePresheaf_app_top]
    change (C.q c).appTop.hom (Scheme.Modules.baseRingToGlobalSections L.E.O' H.U'.toScheme a) =
      Scheme.Modules.baseRingToGlobalSections ℂ famS.fam.Y (φO a)
    rw [Scheme.Modules.baseRingToGlobalSections_apply,
      Scheme.Modules.baseRingToGlobalSections_apply]
    have h1 := congrArg (fun f : (C.fam c).Y ⟶ Spec (.of L.E.O') ↦
      f.appTop ((Scheme.ΓSpecIso (.of L.E.O')).inv a)) (C.hq_over c)
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h1
    refine h1.trans (congrArg ((C.fam c).sY.appTop.hom) ?_)
    exact (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φO)).symm a)
  let x : Γ(famS.ℒ.obj, ⊤) := (C.q c).pullbackSections (TauCeti.tensorPow H.ω k).obj ⊤ s
  let xa : Γ(famS.ℒ.obj, ⊤) := (C.q c).pullbackSections (TauCeti.tensorPow H.ω k).obj ⊤ (a • s)
  have hps : xa = φO a • x := by
    have h1 := ((C.q c).pullbackSections (TauCeti.tensorPow H.ω k).obj ⊤).map_smulₛₗ
      (((H.U'.toScheme.baseRingToStructurePresheaf L.E.O').app (op ⊤)).hom a) s
    exact h1.trans (congrArg (fun r : Γ(famS.fam.Y, ⊤) ↦ r • x) happ)
  dsimp only [evalHodgeRaw, Pi.smul_apply, smul_eq_mul]
  exact congrArg (fun f : HolomorphicHalfSpaceRing F ↦ f.1 τ)
    ((congrArg (hodgeEval famS (fun _ _ ↦ rfl)) hps).trans (map_smul _ (φO a) x))

/-- `(2πi)^{-kg}`-normalized complex Hodge evaluation `Γ(H.ω^{⊗ k}, ⊤) → (Cl⁺(F) → ℍ^F → ℂ)`. -/
def evalHodgeSectionℂ (C : ComplexHodgeEvalData P L Q H φO) (k : ℕ)
    (s : Γ((TauCeti.tensorPow H.ω k).obj, ⊤)) :
    NarrowClassGroup F → HilbertHalfSpace F → ℂ :=
  twoPiIPow F (-(k : ℤ)) • evalHodgeRaw C k s

lemma evalHodgeSectionℂ_holo (C : ComplexHodgeEvalData P L Q H φO) (k : ℕ)
    (s : Γ((TauCeti.tensorPow H.ω k).obj, ⊤)) (c : NarrowClassGroup F) :
    IsHolomorphic (evalHodgeSectionℂ C k s c) :=
  (evalHodgeRaw_holo C k s c).const_smul (twoPiIPow F (-(k : ℤ)))

lemma evalHodgeSectionℂ_add (C : ComplexHodgeEvalData P L Q H φO) (k : ℕ)
    (s₁ s₂ : Γ((TauCeti.tensorPow H.ω k).obj, ⊤)) :
    evalHodgeSectionℂ C k (s₁ + s₂) = evalHodgeSectionℂ C k s₁ + evalHodgeSectionℂ C k s₂ := by
  dsimp only [evalHodgeSectionℂ]; rw [evalHodgeRaw_add, smul_add]

lemma evalHodgeSectionℂ_smul (C : ComplexHodgeEvalData P L Q H φO) (k : ℕ) (a : L.E.O')
    (s : Γ((TauCeti.tensorPow H.ω k).obj, ⊤)) :
    letI : H.U'.toScheme.Over (Spec (.of L.E.O')) := ⟨H.U'.ι ≫ L.sY'⟩
    letI : Module L.E.O' Γ((TauCeti.tensorPow H.ω k).obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
    evalHodgeSectionℂ C k (a • s) = φO a • evalHodgeSectionℂ C k s := by
  let _ : H.U'.toScheme.Over (Spec (.of L.E.O')) := ⟨H.U'.ι ≫ L.sY'⟩
  let _ : Module L.E.O' Γ((TauCeti.tensorPow H.ω k).obj, ⊤) :=
    Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
  dsimp only [evalHodgeSectionℂ]
  rw [evalHodgeRaw_smul C k a s, smul_comm]

/-- `Gamma P 𝔫 c`-invariance of `evalHodgeSectionℂ` on any `L.H₁`-invariant global section. -/
theorem evalHodgeSectionℂ_gamma_of_H1_inv (C : ComplexHodgeEvalData P L Q H φO) (k : ℕ)
    {s : Γ((TauCeti.tensorPow H.ω k).obj, ⊤)}
    (hinv : ∀ h : L.H₁, linSectionsAct (H.linω.tensorPow k) h.1 s = s)
    (c : NarrowClassGroup F) {γ : GL (Fin 2) F} (hγ : γ ∈ Gamma P 𝔫 c) :
    slash (k : ℤ) γ (evalHodgeSectionℂ C k s c) = evalHodgeSectionℂ C k s c := by
  ext τ
  obtain ⟨h, hη, hfib⟩ := C.hgamma₁ c γ hγ τ
  have hraw : evalHodgeRaw C k s c (γ • τ) =
      (automorphyFactor 1 γ τ)⁻¹ ^ k * evalHodgeRaw C k s c τ := by
    rw [evalHodgeRaw_eq_evalViaTriv₁, evalHodgeRaw_eq_evalViaTriv₁]
    nth_rw 1 [← hinv h]
    exact evalViaTriv₁_linSectionsAct H.linω h.1 hη _ _ _ hfib k s
  have hne : automorphyFactor 1 γ τ ≠ 0 := automorphyFactor_one_ne_zero γ τ
  change automorphyFactor (k : ℤ) γ τ * (twoPiIPow F (-(k : ℤ)) * evalHodgeRaw C k s c (γ • τ)) =
    twoPiIPow F (-(k : ℤ)) * evalHodgeRaw C k s c τ
  rw [hraw, automorphyFactor_natCast_eq_pow k γ τ]
  calc (automorphyFactor 1 γ τ) ^ k *
        (twoPiIPow F (-(k : ℤ)) * ((automorphyFactor 1 γ τ)⁻¹ ^ k * evalHodgeRaw C k s c τ))
      = twoPiIPow F (-(k : ℤ)) *
        (((automorphyFactor 1 γ τ) * (automorphyFactor 1 γ τ)⁻¹) ^ k * evalHodgeRaw C k s c τ) := by
          rw [mul_pow]; ring
    _ = twoPiIPow F (-(k : ℤ)) * evalHodgeRaw C k s c τ := by
          rw [mul_inv_cancel₀ hne, one_pow, one_mul]

/-- `diamond 𝔫 𝔞`-equivariance of `evalHodgeSectionℂ` on lifted global sections. -/
theorem evalHodgeSectionℂ_dia_of_lift (C : ComplexHodgeEvalData P L Q H φO) (k : ℕ)
    {s s' : Γ((TauCeti.tensorPow H.ω k).obj, ⊤)}
    (hinv : ∀ h : L.H₁, linSectionsAct (H.linω.tensorPow k) h.1 s = s)
    (hinv' : ∀ h : L.H₁, linSectionsAct (H.linω.tensorPow k) h.1 s' = s')
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
    (hdia : ∀ g : L.G, L.eDia (QuotientGroup.mk g) = rayClassMk (narrowRayModulus 𝔫) 𝔞 →
      s' = linSectionsAct (H.linω.tensorPow k) g s) :
    diamond 𝔫 𝔞 (ofComponents P (k : ℤ) 𝔫 (evalHodgeSectionℂ C k s)) =
      ofComponents P (k : ℤ) 𝔫 (evalHodgeSectionℂ C k s') := by
  refine ofComponents_diamond_eq_of_component_slash P (k : ℤ) 𝔫
    (fun c γ hγ ↦ evalHodgeSectionℂ_gamma_of_H1_inv C k hinv c hγ)
    (fun c γ hγ ↦ evalHodgeSectionℂ_gamma_of_H1_inv C k hinv' c hγ) 𝔞 fun c ↦ ?_
  obtain ⟨c', γ, u, hγ, hu, hrep, hτ⟩ := C.hdia₁ 𝔞 c
  refine ⟨c', γ, u, hγ, hu, hrep, funext fun τ ↦ ?_⟩
  obtain ⟨g, hg, hη, hfib⟩ := hτ τ
  have hraw : evalHodgeRaw C k s' c τ =
      (automorphyFactor 1 γ⁻¹ τ) ^ k * evalHodgeRaw C k s c' (γ⁻¹ • τ) := by
    rw [evalHodgeRaw_eq_evalViaTriv₁, evalHodgeRaw_eq_evalViaTriv₁, hdia g hg]
    exact evalViaTriv₁_linSectionsAct H.linω g hη _ _ _ hfib k s
  change automorphyFactor (k : ℤ) γ⁻¹ τ *
      (twoPiIPow F (-(k : ℤ)) * evalHodgeRaw C k s c' (γ⁻¹ • τ)) =
    twoPiIPow F (-(k : ℤ)) * evalHodgeRaw C k s' c τ
  rw [hraw, automorphyFactor_natCast_eq_pow k γ⁻¹ τ]; ring

end EvalHodgeSection

section AnOOfLift

variable {H : S7HodgeSheafOData L Q} {φO : L.E.O' →+* ℂ}

/-- Complete complex-analytic section evaluation `anOOfLift` combining `liftSectionToHodgePowO`
and `evalHodgeSectionℂ` on `Q.ℒ_even^{⊗ q} ⊗ H.ℰ_O r`. -/
def anOOfLift (H : S7HodgeSheafOData L Q) (hπ_over : projection L.σY' Q.hσ ≫ Q.sBase = L.sY')
    (eℒ : (InvertibleSheaf.pullback (hodgeOpenProj H)).obj Q.ℒ_even ≅
      TauCeti.tensorPow H.ω (2 * H.m))
    (C : ComplexHodgeEvalData P L Q H φO) (q : ℕ) (r : Fin H.m)
    (s₀ : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ H.ℰ_O r, ⊤)) :
    NarrowClassGroup F → HilbertHalfSpace F → ℂ :=
  evalHodgeSectionℂ C (2 * (H.m * q + r.1) + 1) (liftSectionToHodgePowO H hπ_over eℒ q r s₀)

lemma anOOfLift_add (H : S7HodgeSheafOData L Q) (hπ_over : projection L.σY' Q.hσ ≫ Q.sBase = L.sY')
    (eℒ : (InvertibleSheaf.pullback (hodgeOpenProj H)).obj Q.ℒ_even ≅
      TauCeti.tensorPow H.ω (2 * H.m))
    (C : ComplexHodgeEvalData P L Q H φO) (q : ℕ) (r : Fin H.m)
    (s₁ s₂ : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ H.ℰ_O r, ⊤)) :
    anOOfLift H hπ_over eℒ C q r (s₁ + s₂) =
      anOOfLift H hπ_over eℒ C q r s₁ + anOOfLift H hπ_over eℒ C q r s₂ := by
  let _ : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
  let _ : H.U'.toScheme.Over (Spec (.of L.E.O')) := ⟨H.U'.ι ≫ L.sY'⟩
  let _ : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ H.ℰ_O r, ⊤) :=
    Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
  let _ : Module L.E.O' Γ((TauCeti.tensorPow H.ω (2 * (H.m * q + r.1) + 1)).obj, ⊤) :=
    Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
  dsimp only [anOOfLift]
  rw [(liftSectionToHodgePowO H hπ_over eℒ q r).map_add, evalHodgeSectionℂ_add]

lemma anOOfLift_smul (H : S7HodgeSheafOData L Q) (hπ_over : projection L.σY' Q.hσ ≫ Q.sBase = L.sY')
    (eℒ : (InvertibleSheaf.pullback (hodgeOpenProj H)).obj Q.ℒ_even ≅
      TauCeti.tensorPow H.ω (2 * H.m))
    (C : ComplexHodgeEvalData P L Q H φO) (q : ℕ) (r : Fin H.m) (a : L.E.O')
    (s₀ : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ H.ℰ_O r, ⊤)) :
    letI : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
    letI : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ H.ℰ_O r, ⊤) :=
      Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
    anOOfLift H hπ_over eℒ C q r (a • s₀) = φO a • anOOfLift H hπ_over eℒ C q r s₀ := by
  let _ : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
  let _ : H.U'.toScheme.Over (Spec (.of L.E.O')) := ⟨H.U'.ι ≫ L.sY'⟩
  let _ : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ H.ℰ_O r, ⊤) :=
    Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
  let _ : Module L.E.O' Γ((TauCeti.tensorPow H.ω (2 * (H.m * q + r.1) + 1)).obj, ⊤) :=
    Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
  dsimp only [anOOfLift]
  rw [(liftSectionToHodgePowO H hπ_over eℒ q r).map_smul, evalHodgeSectionℂ_smul]

lemma anOOfLift_holo (H : S7HodgeSheafOData L Q) (hπ_over : projection L.σY' Q.hσ ≫ Q.sBase = L.sY')
    (eℒ : (InvertibleSheaf.pullback (hodgeOpenProj H)).obj Q.ℒ_even ≅
      TauCeti.tensorPow H.ω (2 * H.m))
    (C : ComplexHodgeEvalData P L Q H φO) (q : ℕ) (r : Fin H.m)
    (s₀ : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ H.ℰ_O r, ⊤)) (c : NarrowClassGroup F) :
    IsHolomorphic (anOOfLift H hπ_over eℒ C q r s₀ c) :=
  evalHodgeSectionℂ_holo C _ _ c

lemma anOOfLift_gamma (H : S7HodgeSheafOData L Q)
    (hπ_over : projection L.σY' Q.hσ ≫ Q.sBase = L.sY')
    (eℒ : (InvertibleSheaf.pullback (hodgeOpenProj H)).obj Q.ℒ_even ≅
      TauCeti.tensorPow H.ω (2 * H.m))
    (heℒ : LinearizationEquiv
      (pureDeckLinearization (restrictAction L.σY' H.hU'_inv) (hodgeOpenProj H)
        (hodgeOpenProj_inv H) Q.ℒ_even.obj)
      (H.linω.tensorPow (2 * H.m)) eℒ.hom.hom)
    (C : ComplexHodgeEvalData P L Q H φO) (q : ℕ) (r : Fin H.m)
    (s₀ : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ H.ℰ_O r, ⊤))
    (c : NarrowClassGroup F) (γ : GL (Fin 2) F) (hγ : γ ∈ Gamma P 𝔫 c) :
    slash (2 * (H.m * q + r.1) + 1 : ℤ) γ (anOOfLift H hπ_over eℒ C q r s₀ c) =
      anOOfLift H hπ_over eℒ C q r s₀ c := by
  have hnat : ((2 * (H.m * q + r.1) + 1 : ℕ) : ℤ) = (2 * (H.m * q + r.1) + 1 : ℤ) := by push_cast; rfl
  rw [← hnat]
  exact evalHodgeSectionℂ_gamma_of_H1_inv C (2 * (H.m * q + r.1) + 1)
    (fun h ↦ liftSectionToHodgePowO_H1_inv H hπ_over eℒ heℒ q r h s₀) c hγ

lemma anOOfLift_dia (H : S7HodgeSheafOData L Q)
    (hπ_over : projection L.σY' Q.hσ ≫ Q.sBase = L.sY')
    (eℒ : (InvertibleSheaf.pullback (hodgeOpenProj H)).obj Q.ℒ_even ≅
      TauCeti.tensorPow H.ω (2 * H.m))
    (heℒ : LinearizationEquiv
      (pureDeckLinearization (restrictAction L.σY' H.hU'_inv) (hodgeOpenProj H)
        (hodgeOpenProj_inv H) Q.ℒ_even.obj)
      (H.linω.tensorPow (2 * H.m)) eℒ.hom.hom)
    (C : ComplexHodgeEvalData P L Q H φO) (q : ℕ) (r : Fin H.m)
    (s₀ : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ H.ℰ_O r, ⊤))
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) :
    diamond 𝔫 𝔞 (ofComponents P (2 * (H.m * q + r.1) + 1 : ℤ) 𝔫
        (anOOfLift H hπ_over eℒ C q r s₀)) =
      ofComponents P (2 * (H.m * q + r.1) + 1 : ℤ) 𝔫
        (anOOfLift H hπ_over eℒ C q r (sectionsAction ⊤
          (tensorLeftAction (TauCeti.tensorPow Q.ℒ_even q).obj (H.ρℰ_O r))
          (rayClassMk (narrowRayModulus 𝔫) 𝔞) s₀)) := by
  have hnat : ((2 * (H.m * q + r.1) + 1 : ℕ) : ℤ) = (2 * (H.m * q + r.1) + 1 : ℤ) := by push_cast; rfl
  rw [← hnat]
  refine evalHodgeSectionℂ_dia_of_lift C (2 * (H.m * q + r.1) + 1)
    (fun h ↦ liftSectionToHodgePowO_H1_inv H hπ_over eℒ heℒ q r h s₀)
    (fun h ↦ liftSectionToHodgePowO_H1_inv H hπ_over eℒ heℒ q r h _) 𝔞 fun g hg ↦ ?_
  rw [← hg]
  exact liftSectionToHodgePowO_diamond H hπ_over eℒ heℒ q r g s₀

end AnOOfLift

end Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
