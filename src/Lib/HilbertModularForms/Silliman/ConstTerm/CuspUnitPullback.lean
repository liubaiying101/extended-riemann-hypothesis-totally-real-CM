module

public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticAndCuspBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.ClosedBoundary
public import Lib.HilbertModularForms.Silliman.ConstTerm.OLevelBoundary
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import Mathlib.Tactic.HaveI
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Cusp Unit Rescaling and Proper Flat Global-Section Base Change

1. `uNormOfCuspUnit`, `uNormOfBdryAlgUnit`, `uNormOfBdryUnit`: unconditional `K₁`, `BorelPlus`, and
   `G_dia`-invariant adelic unit multipliers on `C_pkSpace p k 𝔫 R'` from cusp/boundary units,
   matching `cuspPointwiseAct`.
2. `globalSectionsPullbackEquiv`: `R' ⊗[O] Γ(ℱ_O, ⊤) ≃ₗ[R'] Γ(p_bc^* ℱ_O, ⊤)` on any proper
   scheme `Y_O` over `Spec (.of O)` along flat `O →+* R'`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing Limits NumberField Opposite TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields Lib.BrumerStark Lib.HilbertModularForms
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman
  Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

attribute [local instance] instAlgebra_O'_extRing instAlgebra_R'_bdryExtRing

section CuspUnitRescaling

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Lift any cusp-indexed unit family `u : CuspPUnramFin p 𝔫 → Sˣ` to an adelic function
`GL (Fin 2) 𝔸ᶠ → Sˣ` equal to `1` outside `CuspPUnram p 𝔫`. -/
def uNormOfCuspUnit {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {S : Type*} [CommRing S]
    (u : CuspPUnramFin p 𝔫 → Sˣ) : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → Sˣ :=
  fun g ↦ open Classical in
    if h : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 then u ⟨mkAdelicCusp 𝔫 g, h⟩ else 1

omit [NumberField.IsTotallyReal F] in
theorem uNormOfCuspUnit_K1 {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {S : Type*} [CommRing S]
    (u : CuspPUnramFin p 𝔫 → Sˣ) (g w : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (hw : w ∈ K1 𝔫) :
    uNormOfCuspUnit u (g * w) = uNormOfCuspUnit u g := by
  classical
  have hm : mkAdelicCusp 𝔫 (g * w) = mkAdelicCusp 𝔫 g :=
    Quotient.sound ⟨1, one_mem _, w⁻¹, inv_mem hw, by
      rw [map_one, one_mul, mul_assoc, mul_inv_cancel, mul_one]⟩
  dsimp only [uNormOfCuspUnit]
  by_cases hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫
  · have hg' : mkAdelicCusp 𝔫 (g * w) ∈ CuspPUnram p 𝔫 := hm.symm ▸ hg
    simp only [hg, hg', ↓reduceDIte]
    exact congrArg u (Subtype.ext hm)
  · have hg' : mkAdelicCusp 𝔫 (g * w) ∉ CuspPUnram p 𝔫 := by rwa [hm]
    simp only [hg, hg', ↓reduceDIte]

omit [NumberField.IsTotallyReal F] in
theorem uNormOfCuspUnit_borel {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {S : Type*} [CommRing S]
    (u : CuspPUnramFin p 𝔫 → Sˣ) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (b : GL (Fin 2) F)
    (hb : b ∈ BorelPlus F) :
    uNormOfCuspUnit u (diagEmb b * g) = uNormOfCuspUnit u g := by
  classical
  have hm : mkAdelicCusp 𝔫 (diagEmb b * g) = mkAdelicCusp 𝔫 g :=
    Quotient.sound ⟨b⁻¹, inv_mem hb, 1, one_mem _, by
      rw [map_inv, ← mul_assoc, inv_mul_cancel, one_mul, mul_one]⟩
  dsimp only [uNormOfCuspUnit]
  by_cases hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫
  · have hg' : mkAdelicCusp 𝔫 (diagEmb b * g) ∈ CuspPUnram p 𝔫 := hm.symm ▸ hg
    simp only [hg, hg', ↓reduceDIte]
    exact congrArg u (Subtype.ext hm)
  · have hg' : mkAdelicCusp 𝔫 (diagEmb b * g) ∉ CuspPUnram p 𝔫 := by rwa [hm]
    simp only [hg, hg', ↓reduceDIte]

omit [NumberField.IsTotallyReal F] in
theorem uNormOfCuspUnit_dia {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {S : Type*} [CommRing S]
    (u : CuspPUnramFin p 𝔫 → Sˣ)
    (hu_dia : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
      (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
      (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
      u ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ = u ⟨mkAdelicCusp 𝔫 g, hg⟩)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    uNormOfCuspUnit u (g * scalarGL (primeToIdele 𝔫 𝔞)) = uNormOfCuspUnit u g := by
  classical
  have hiff := mem_CuspPUnram_mul_scalarGL_iff p 𝔫 (primeToIdele 𝔫 𝔞) g
  dsimp only [uNormOfCuspUnit]
  by_cases hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫
  · have hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫 := hiff.mpr hg
    simp only [hg, hg', ↓reduceDIte]
    exact hu_dia 𝔞 g hg hg'
  · have hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∉ CuspPUnram p 𝔫 := mt hiff.mp hg
    simp only [hg, hg', ↓reduceDIte]

omit [NumberField.IsTotallyReal F] in
theorem cuspUnitMulEquiv_uNormOfCuspUnit {p : ℕ} (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰}
    {S : Type*} [CommRing S] (u : CuspPUnramFin p 𝔫 → Sˣ) (q : ℕ) (φ : C_pkSpace p k 𝔫 S) :
    cuspUnitMulEquiv (fun g ↦ uNormOfCuspUnit u g ^ q)
        (fun g w hw ↦ by rw [uNormOfCuspUnit_K1 u g w hw])
        (fun g b hb ↦ by rw [uNormOfCuspUnit_borel u g b hb]) φ =
      cuspPointwiseAct k (fun c ↦ (u c : S) ^ q) φ := by
  classical
  apply Subtype.ext; funext g
  change ((uNormOfCuspUnit u g ^ q : Sˣ) : S) * φ.1 g =
    if h : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 then (u ⟨mkAdelicCusp 𝔫 g, h⟩ : S) ^ q * φ.1 g else 0
  by_cases hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫
  · simp only [hg, ↓reduceDIte, uNormOfCuspUnit, Units.val_pow_eq_pow_val]
  · simp only [hg, ↓reduceDIte, φ.2.1 g hg, mul_zero]
/-- Adelic cusp unit `GL (Fin 2) 𝔸ᶠ → R'ˣ` attached to a unit `a : B.A_bdryˣ`. -/
def uNormOfBdryAlgUnit {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰} {R' : Type}
    [CommRing R'] [IsNoetherianRing R'] (B : S7BaseChangeInput p 𝔫 R') (a : B.A_bdryˣ) :
    GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R'ˣ :=
  uNormOfCuspUnit fun c ↦
    Units.map ((Pi.evalRingHom (fun _ ↦ R') c).comp B.σ_cusp.toRingHom).toMonoidHom a

theorem uNormOfBdryAlgUnit_K1 {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰} {R' : Type}
    [CommRing R'] [IsNoetherianRing R'] (B : S7BaseChangeInput p 𝔫 R') (a : B.A_bdryˣ)
    (g w : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (hw : w ∈ K1 𝔫) :
    uNormOfBdryAlgUnit B a (g * w) = uNormOfBdryAlgUnit B a g :=
  uNormOfCuspUnit_K1 _ g w hw

theorem uNormOfBdryAlgUnit_borel {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰} {R' : Type}
    [CommRing R'] [IsNoetherianRing R'] (B : S7BaseChangeInput p 𝔫 R') (a : B.A_bdryˣ)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (b : GL (Fin 2) F) (hb : b ∈ BorelPlus F) :
    uNormOfBdryAlgUnit B a (diagEmb b * g) = uNormOfBdryAlgUnit B a g :=
  uNormOfCuspUnit_borel _ g b hb

theorem uNormOfBdryAlgUnit_dia {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰} {R' : Type}
    [CommRing R'] [IsNoetherianRing R'] (B : S7BaseChangeInput p 𝔫 R') (a : B.A_bdryˣ)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    uNormOfBdryAlgUnit B a (g * scalarGL (primeToIdele 𝔫 𝔞)) = uNormOfBdryAlgUnit B a g :=
  uNormOfCuspUnit_dia _
    (fun 𝔞' g' hg hg' ↦ Units.ext <| B.hσ_cusp_dia a.1 𝔞' g' hg hg') 𝔞 g

theorem cuspUnitMulEquiv_uNormOfBdryAlgUnit {p : ℕ} [Fact p.Prime] (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰}
    {R' : Type} [CommRing R'] [IsNoetherianRing R'] (B : S7BaseChangeInput p 𝔫 R')
    (a : B.A_bdryˣ) (q : ℕ) (φ : C_pkSpace p k 𝔫 R') :
    cuspUnitMulEquiv (fun g ↦ uNormOfBdryAlgUnit B a g ^ q)
        (fun g w hw ↦ by rw [uNormOfBdryAlgUnit_K1 B a g w hw])
        (fun g b hb ↦ by rw [uNormOfBdryAlgUnit_borel B a g b hb]) φ =
      cuspPointwiseAct k (B.σ_cusp (a.1 ^ q)) φ := by
  refine (cuspUnitMulEquiv_uNormOfCuspUnit k _ q φ).trans ?_
  exact congrArg (fun f ↦ cuspPointwiseAct k f φ) <| funext fun c ↦ by simp [map_pow]

/-- Adelic cusp unit `GL (Fin 2) 𝔸ᶠ → R'ˣ` attached to an `O`-level unit `a : CB.A_Oˣ`. -/
def uNormOfBdryUnit {O R' : Type} [CommRing O] [CommRing R'] [Algebra O R']
    {Y_O : Scheme.{0}} {s_O : Y_O ⟶ Spec (.of O)} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)} (CB : S7ClosedBoundaryO O s_O p 𝔫 sec)
    (a : CB.A_Oˣ) : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R'ˣ :=
  uNormOfCuspUnit fun c ↦
    Units.map ((Pi.evalRingHom (fun _ ↦ R') c).comp
      ((CB.σ_cusp R').toRingHom.comp
        (Algebra.TensorProduct.includeLeftRingHom (R := O) (A := CB.A_O) (B := R')))).toMonoidHom a

omit [NumberField.IsTotallyReal F] in
theorem uNormOfBdryUnit_K1 {O R' : Type} [CommRing O] [CommRing R'] [Algebra O R']
    {Y_O : Scheme.{0}} {s_O : Y_O ⟶ Spec (.of O)} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)} (CB : S7ClosedBoundaryO O s_O p 𝔫 sec)
    (a : CB.A_Oˣ) (g w : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (hw : w ∈ K1 𝔫) :
    uNormOfBdryUnit CB a (g * w) = uNormOfBdryUnit (R' := R') CB a g :=
  uNormOfCuspUnit_K1 _ g w hw

omit [NumberField.IsTotallyReal F] in
theorem uNormOfBdryUnit_borel {O R' : Type} [CommRing O] [CommRing R'] [Algebra O R']
    {Y_O : Scheme.{0}} {s_O : Y_O ⟶ Spec (.of O)} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)} (CB : S7ClosedBoundaryO O s_O p 𝔫 sec)
    (a : CB.A_Oˣ) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (b : GL (Fin 2) F) (hb : b ∈ BorelPlus F) :
    uNormOfBdryUnit CB a (diagEmb b * g) = uNormOfBdryUnit (R' := R') CB a g :=
  uNormOfCuspUnit_borel _ g b hb

omit [NumberField.IsTotallyReal F] in
theorem uNormOfBdryUnit_dia {O R' : Type} [CommRing O] [CommRing R'] [Algebra O R']
    {Y_O : Scheme.{0}} {s_O : Y_O ⟶ Spec (.of O)} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)} (CB : S7ClosedBoundaryO O s_O p 𝔫 sec)
    (a : CB.A_Oˣ) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    uNormOfBdryUnit CB a (g * scalarGL (primeToIdele 𝔫 𝔞)) =
      uNormOfBdryUnit (R' := R') CB a g :=
  uNormOfCuspUnit_dia _
    (fun 𝔞' g' hg hg' ↦ Units.ext <| CB.hσ_cusp_dia R' (a.1 ⊗ₜ[O] 1) 𝔞' g' hg hg') 𝔞 g

end CuspUnitRescaling
section GlobalSectionsPullback

lemma presheaf_map_baseRing_smul {R' : Type} [CommRing R'] {Y' : Scheme.{0}}
    [Y'.Over (Spec (.of R'))] (𝒩 : Y'.Modules) {U V : Y'.Opens} (h : U = V) (r : R')
    (x : Γ(𝒩, U)) :
    letI : Module R' Γ(𝒩, U) := Scheme.Modules.sectionsBaseModule R' 𝒩 U
    letI : Module R' Γ(𝒩, V) := Scheme.Modules.sectionsBaseModule R' 𝒩 V
    𝒩.presheaf.map (eqToHom h.symm).op (r • x) = r • 𝒩.presheaf.map (eqToHom h.symm).op x := by
  let _ : Module R' Γ(𝒩, U) := Scheme.Modules.sectionsBaseModule R' 𝒩 U
  let _ : Module R' Γ(𝒩, V) := Scheme.Modules.sectionsBaseModule R' 𝒩 V
  subst h
  change 𝒩.presheaf.map (𝟙 (op U)) (r • x) = r • 𝒩.presheaf.map (𝟙 (op U)) x
  simp

/-- `R'`-linear equivalence between `Γ(𝒩, p_bc ⁻¹ᵁ ⊤)` and `Γ(𝒩, ⊤)` along
`p_bc ⁻¹ᵁ ⊤ = ⊤`. -/
def sectionsPreimageTopEquiv {R' : Type} [CommRing R'] {Y' Y_O : Scheme.{0}}
    (p_bc : Y' ⟶ Y_O) [Y'.Over (Spec (.of R'))] (𝒩 : Y'.Modules) :
    letI : Module R' Γ(𝒩, p_bc ⁻¹ᵁ ⊤) := Scheme.Modules.sectionsBaseModule R' 𝒩 (p_bc ⁻¹ᵁ ⊤)
    letI : Module R' Γ(𝒩, ⊤) := Scheme.Modules.sectionsBaseModule R' 𝒩 ⊤
    Γ(𝒩, p_bc ⁻¹ᵁ ⊤) ≃ₗ[R'] Γ(𝒩, ⊤) :=
  letI : Module R' Γ(𝒩, p_bc ⁻¹ᵁ ⊤) := Scheme.Modules.sectionsBaseModule R' 𝒩 (p_bc ⁻¹ᵁ ⊤)
  letI : Module R' Γ(𝒩, ⊤) := Scheme.Modules.sectionsBaseModule R' 𝒩 ⊤
  let htop : p_bc ⁻¹ᵁ ⊤ = ⊤ := Scheme.Hom.preimage_top p_bc
  let f : Γ(𝒩, p_bc ⁻¹ᵁ ⊤) →ₗ[R'] Γ(𝒩, ⊤) :=
    { toFun := 𝒩.presheaf.map (eqToHom htop.symm).op
      map_add' := fun x y ↦ map_add _ x y
      map_smul' := fun r x ↦ presheaf_map_baseRing_smul 𝒩 htop r x }
  let g : Γ(𝒩, ⊤) →ₗ[R'] Γ(𝒩, p_bc ⁻¹ᵁ ⊤) :=
    { toFun := 𝒩.presheaf.map (eqToHom htop).op
      map_add' := fun x y ↦ map_add _ x y
      map_smul' := fun r x ↦ presheaf_map_baseRing_smul 𝒩 htop.symm r x }
  LinearEquiv.ofLinearMap f g
    (LinearMap.ext fun x ↦ by
      change 𝒩.presheaf.map (eqToHom htop.symm).op (𝒩.presheaf.map (eqToHom htop).op x) = x
      rw [← ConcreteCategory.comp_apply, ← 𝒩.presheaf.map_comp, ← op_comp, eqToHom_trans,
        eqToHom_refl, op_id, 𝒩.presheaf.map_id, ConcreteCategory.id_apply])
    (LinearMap.ext fun x ↦ by
      change 𝒩.presheaf.map (eqToHom htop).op (𝒩.presheaf.map (eqToHom htop.symm).op x) = x
      rw [← ConcreteCategory.comp_apply, ← 𝒩.presheaf.map_comp, ← op_comp, eqToHom_trans,
        eqToHom_refl, op_id, 𝒩.presheaf.map_id, ConcreteCategory.id_apply])

/-- Flat base change of global sections `R' ⊗[O] Γ(ℱ_O, ⊤) ≃ₗ[R'] Γ(p_bc^* ℱ_O, ⊤)` on any
proper scheme `Y_O` over `Spec (.of O)`. -/
def globalSectionsPullbackEquiv {O R' : Type} [CommRing O] [CommRing R'] [Algebra O R']
    [Module.Flat O R'] {Y_O : Scheme.{0}} (s_O : Y_O ⟶ Spec (.of O)) (hprop : IsProper s_O)
    (ℱ_O : Y_O.Modules) [ℱ_O.IsQuasicoherent] :
    let Y' := pullback s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))
    let p_bc : Y' ⟶ Y_O := pullback.fst s_O _
    letI : Y_O.Over (Spec (.of O)) := ⟨s_O⟩
    letI : Y'.Over (Spec (.of R')) := ⟨pullback.snd s_O _⟩
    letI : Module O Γ(ℱ_O, ⊤) := Scheme.Modules.sectionsBaseModule O ℱ_O ⊤
    letI : Module R' Γ((Scheme.Modules.pullback p_bc).obj ℱ_O, ⊤) :=
      Scheme.Modules.sectionsBaseModule R' ((Scheme.Modules.pullback p_bc).obj ℱ_O) ⊤
    R' ⊗[O] Γ(ℱ_O, ⊤) ≃ₗ[R'] Γ((Scheme.Modules.pullback p_bc).obj ℱ_O, ⊤) :=
  let Y' := pullback s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))
  let p_bc : Y' ⟶ Y_O := pullback.fst s_O _
  letI : IsProper s_O := hprop
  letI : Y_O.Over (Spec (.of O)) := ⟨s_O⟩
  letI : Y'.Over (Spec (.of R')) := ⟨pullback.snd s_O _⟩
  letI : CompactSpace Y_O := QuasiCompact.compactSpace_of_compactSpace s_O
  letI : QuasiSeparatedSpace Y_O := quasiSeparatedSpace_of_quasiSeparated s_O
  letI : Algebra O Γ(Y_O, ⊤) := ((Y_O.baseRingToStructurePresheaf O).app (op ⊤)).hom.toAlgebra
  letI : Algebra R' Γ(Y', p_bc ⁻¹ᵁ ⊤) :=
    ((Y'.baseRingToStructurePresheaf R').app (op (p_bc ⁻¹ᵁ ⊤))).hom.toAlgebra
  letI : Module O Γ(ℱ_O, ⊤) := Scheme.Modules.sectionsBaseModule O ℱ_O ⊤
  letI : Module R' Γ((Scheme.Modules.pullback p_bc).obj ℱ_O, p_bc ⁻¹ᵁ ⊤) :=
    Scheme.Modules.sectionsBaseModule R' ((Scheme.Modules.pullback p_bc).obj ℱ_O) (p_bc ⁻¹ᵁ ⊤)
  letI : Module O Γ((Scheme.Modules.pullback p_bc).obj ℱ_O, p_bc ⁻¹ᵁ ⊤) :=
    Module.compHom _ (algebraMap O R')
  letI : IsScalarTower O Γ(Y_O, ⊤) Γ(ℱ_O, ⊤) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  letI : IsScalarTower R' Γ(Y', p_bc ⁻¹ᵁ ⊤) Γ((Scheme.Modules.pullback p_bc).obj ℱ_O, p_bc ⁻¹ᵁ ⊤) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  letI : IsScalarTower O R' Γ((Scheme.Modules.pullback p_bc).obj ℱ_O, p_bc ⁻¹ᵁ ⊤) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let hBC := p_bc.isBaseChange_pullbackSections_of_isQuasiSeparated (R := O) (S := R')
    (M := ℱ_O) (U := ⊤) (IsPullback.of_hasPullback s_O _) isCompact_univ isQuasiSeparated_univ
  hBC.equiv.trans (sectionsPreimageTopEquiv p_bc ((Scheme.Modules.pullback p_bc).obj ℱ_O))

theorem globalSectionsPullbackEquiv_tmul {O R' : Type} [CommRing O] [CommRing R'] [Algebra O R']
    [Module.Flat O R'] {Y_O : Scheme.{0}} (s_O : Y_O ⟶ Spec (.of O)) (hprop : IsProper s_O)
    (ℱ_O : Y_O.Modules) [ℱ_O.IsQuasicoherent] (c : R') (s₀ : Γ(ℱ_O, ⊤)) :
    let Y' := pullback s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))
    let p_bc : Y' ⟶ Y_O := pullback.fst s_O _
    letI : Y_O.Over (Spec (.of O)) := ⟨s_O⟩
    letI : Y'.Over (Spec (.of R')) := ⟨pullback.snd s_O _⟩
    letI : Module O Γ(ℱ_O, ⊤) := Scheme.Modules.sectionsBaseModule O ℱ_O ⊤
    letI : Module R' Γ((Scheme.Modules.pullback p_bc).obj ℱ_O, ⊤) :=
      Scheme.Modules.sectionsBaseModule R' ((Scheme.Modules.pullback p_bc).obj ℱ_O) ⊤
    globalSectionsPullbackEquiv s_O hprop ℱ_O (c ⊗ₜ[O] s₀) =
      c • ((Scheme.Modules.pullback p_bc).obj ℱ_O).presheaf.map
        (eqToHom (Scheme.Hom.preimage_top p_bc).symm).op
        (p_bc.pullbackSections ℱ_O ⊤ s₀) := by
  let Y' := pullback s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))
  let p_bc : Y' ⟶ Y_O := pullback.fst s_O _
  let _ : IsProper s_O := hprop
  let _ : Y_O.Over (Spec (.of O)) := ⟨s_O⟩
  let _ : Y'.Over (Spec (.of R')) := ⟨pullback.snd s_O _⟩
  let _ : Algebra O Γ(Y_O, ⊤) := ((Y_O.baseRingToStructurePresheaf O).app (op ⊤)).hom.toAlgebra
  let _ : Algebra R' Γ(Y', p_bc ⁻¹ᵁ ⊤) :=
    ((Y'.baseRingToStructurePresheaf R').app (op (p_bc ⁻¹ᵁ ⊤))).hom.toAlgebra
  let _ : Module O Γ(ℱ_O, ⊤) := Scheme.Modules.sectionsBaseModule O ℱ_O ⊤
  let _ : Module R' Γ((Scheme.Modules.pullback p_bc).obj ℱ_O, p_bc ⁻¹ᵁ ⊤) :=
    Scheme.Modules.sectionsBaseModule R' ((Scheme.Modules.pullback p_bc).obj ℱ_O) (p_bc ⁻¹ᵁ ⊤)
  let _ : Module O Γ((Scheme.Modules.pullback p_bc).obj ℱ_O, p_bc ⁻¹ᵁ ⊤) :=
    Module.compHom _ (algebraMap O R')
  let _ : IsScalarTower O Γ(Y_O, ⊤) Γ(ℱ_O, ⊤) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : IsScalarTower R' Γ(Y', p_bc ⁻¹ᵁ ⊤) Γ((Scheme.Modules.pullback p_bc).obj ℱ_O, p_bc ⁻¹ᵁ ⊤) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : IsScalarTower O R' Γ((Scheme.Modules.pullback p_bc).obj ℱ_O, p_bc ⁻¹ᵁ ⊤) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : Module R' Γ((Scheme.Modules.pullback p_bc).obj ℱ_O, ⊤) :=
    Scheme.Modules.sectionsBaseModule R' ((Scheme.Modules.pullback p_bc).obj ℱ_O) ⊤
  dsimp only [globalSectionsPullbackEquiv, LinearEquiv.trans_apply]
  rw [IsBaseChange.equiv_tmul, LinearEquiv.map_smul]
  congr 1
  change (((Scheme.Modules.pullback p_bc).obj ℱ_O).presheaf.map
      (eqToHom (Scheme.Hom.preimage_top p_bc).symm).op)
      (p_bc.pullbackSectionsBaseLinear ℱ_O ⊤ _ s₀) = _
  rw [Scheme.Hom.pullbackSectionsBaseLinear_apply]

theorem globalSectionsPullbackEquiv_naturality {O R' : Type} [CommRing O] [CommRing R']
    [Algebra O R'] [Module.Flat O R'] {Y_O : Scheme.{0}} (s_O : Y_O ⟶ Spec (.of O))
    (hprop : IsProper s_O) {ℱ_O 𝒢_O : Y_O.Modules} [ℱ_O.IsQuasicoherent] [𝒢_O.IsQuasicoherent]
    (f : ℱ_O ⟶ 𝒢_O) (c : R') (s₀ : Γ(ℱ_O, ⊤)) :
    let Y' := pullback s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))
    let p_bc : Y' ⟶ Y_O := pullback.fst s_O _
    letI : Y_O.Over (Spec (.of O)) := ⟨s_O⟩
    letI : Module O Γ(ℱ_O, ⊤) := Scheme.Modules.sectionsBaseModule O ℱ_O ⊤
    letI : Module O Γ(𝒢_O, ⊤) := Scheme.Modules.sectionsBaseModule O 𝒢_O ⊤
    ((sectionsFunctor ⊤).map ((Scheme.Modules.pullback p_bc).map f)).hom
        (globalSectionsPullbackEquiv s_O hprop ℱ_O (c ⊗ₜ[O] s₀)) =
      globalSectionsPullbackEquiv s_O hprop 𝒢_O
        (c ⊗ₜ[O] ((sectionsFunctor ⊤).map f).hom s₀) := by
  let Y' := pullback s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))
  let p_bc : Y' ⟶ Y_O := pullback.fst s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))
  let _ : Y_O.Over (Spec (.of O)) := ⟨s_O⟩
  let _ : Y'.Over (Spec (.of R')) := ⟨pullback.snd s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))⟩
  let _ : Algebra R' Γ(Y', ⊤) := ((Y'.baseRingToStructurePresheaf R').app (op ⊤)).hom.toAlgebra
  let _ : Module O Γ(ℱ_O, ⊤) := Scheme.Modules.sectionsBaseModule O ℱ_O ⊤
  let _ : Module O Γ(𝒢_O, ⊤) := Scheme.Modules.sectionsBaseModule O 𝒢_O ⊤
  let _ : Module R' Γ((Scheme.Modules.pullback p_bc).obj ℱ_O, ⊤) :=
    Scheme.Modules.sectionsBaseModule R' ((Scheme.Modules.pullback p_bc).obj ℱ_O) ⊤
  let _ : Module R' Γ((Scheme.Modules.pullback p_bc).obj 𝒢_O, ⊤) :=
    Scheme.Modules.sectionsBaseModule R' ((Scheme.Modules.pullback p_bc).obj 𝒢_O) ⊤
  dsimp only
  rw [globalSectionsPullbackEquiv_tmul s_O hprop ℱ_O c s₀,
    globalSectionsPullbackEquiv_tmul s_O hprop 𝒢_O c (((sectionsFunctor ⊤).map f).hom s₀)]
  have hc_smul := LinearMap.map_smul
    ((sectionsFunctor ⊤).map ((Scheme.Modules.pullback p_bc).map f)).hom
    (((Y'.baseRingToStructurePresheaf R').app (op ⊤)).hom c)
    (((Scheme.Modules.pullback p_bc).obj ℱ_O).presheaf.map
      (eqToHom (Scheme.Hom.preimage_top p_bc).symm).op
      (p_bc.pullbackSections ℱ_O ⊤ s₀))
  refine hc_smul.trans ?_
  congr 1
  change (((Scheme.Modules.pullback p_bc).map f).app ⊤)
      (((Scheme.Modules.pullback p_bc).obj ℱ_O).presheaf.map
        (eqToHom (Scheme.Hom.preimage_top p_bc).symm).op
        (p_bc.pullbackSections ℱ_O ⊤ s₀)) =
    ((Scheme.Modules.pullback p_bc).obj 𝒢_O).presheaf.map
      (eqToHom (Scheme.Hom.preimage_top p_bc).symm).op
      (p_bc.pullbackSections 𝒢_O ⊤ (f.app ⊤ s₀))
  exact (PresheafOfModules.naturality_apply (((Scheme.Modules.pullback p_bc).map f).val)
    (eqToHom (Scheme.Hom.preimage_top p_bc).symm).op (p_bc.pullbackSections ℱ_O ⊤ s₀)).trans
    (congrArg (((Scheme.Modules.pullback p_bc).obj 𝒢_O).presheaf.map
      (eqToHom (Scheme.Hom.preimage_top p_bc).symm).op)
      (p_bc.pullbackSections_naturality ℱ_O ⊤ f s₀))

end GlobalSectionsPullback
end Lib.HilbertModularForms.Silliman.ConstTerm
