module

public import Lib.HilbertModularForms.Geometry.Engine.GAGA.AllCuspNormConst
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.Interface
public import Lib.HilbertModularForms.Geometry.Engine.RMConcreteCyclotomicModelInst
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Cyclotomic Minimal-Compactification Bridge: `RouteCppGAGAPkg` → `RMCyclotomicMinCompactData`

Instantiates `RMConcreteCyclotomicModelInst.RMCyclotomicMinCompactData P k 𝔫 m` (with
`galL = σ ⊗ id` on `K₁(𝔫)`-invariants) from `RouteCppGAGAPkg` and `AllCuspNormConst`, proving
`an`, `han_surj`, `han_qExp`, `han_cusp`, `hker_cusp`, and `han_diamond` from all-cusps
`normConstTerm`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  NumberField TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open scoped Classical Matrix nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine.GAGA

section CyclotomicBridge

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **`S3` Consumer Bridge into `RMCyclotomicMinCompactData`:**
wires a `RouteCppGAGAPkg` on `ℂ ⊗[K] (K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤))` (with integral `qO`, finite
`O_N`-generators, rational cusp map `cM`, diamond `diaK`, and `N3` Galois action `galL`) directly
into `RMConcreteCyclotomicModelInst.RMCyclotomicMinCompactData P k 𝔫 m`. -/
def rmCyclotomicMinCompactData_of_routeCppGAGA {P : PolarizationData F} {p : ℕ} {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {m : ℕ} [NeZero m] [Algebra (CyclotomicField m ℚ) ℂ]
    (N : ℕ) (hN : N ≠ 0) (Y_O : Scheme.{0})
    (toBase : Y_O ⟶ Spec (.of (Localization.Away (N : 𝓞 (CyclotomicField m ℚ)))))
    (ℒ_O : InvertibleSheaf Y_O)
    (qO :
      let O_N := Localization.Away (N : 𝓞 (CyclotomicField m ℚ))
      letI : Y_O.Over (Spec (.of O_N)) := ⟨toBase⟩
      letI : Module O_N Γ(ℒ_O.obj, ⊤) := Scheme.Modules.sectionsBaseModule O_N ℒ_O.obj ⊤
      Γ(ℒ_O.obj, ⊤) →ₗ[O_N] QExpansion F O_N)
    (hqO_inj : Function.Injective qO)
    (d : ℕ) (gens : Fin d → Γ(ℒ_O.obj, ⊤))
    (hgens_span :
      let O_N := Localization.Away (N : 𝓞 (CyclotomicField m ℚ))
      letI : Y_O.Over (Spec (.of O_N)) := ⟨toBase⟩
      letI : Module O_N Γ(ℒ_O.obj, ⊤) := Scheme.Modules.sectionsBaseModule O_N ℒ_O.obj ⊤
      Submodule.span O_N (Set.range gens) = ⊤)
    (hgens_bdd : ∀ j : Fin d, ∃ r : ℕ,
      (∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ a : 𝓞 (CyclotomicField m ℚ),
        algebraMap (𝓞 (CyclotomicField m ℚ)) _ a = (N : _) ^ r * (qO (gens j)).1 𝔪) ∧
      (∀ cl : NarrowClassGroup F, ∃ a : 𝓞 (CyclotomicField m ℚ),
        algebraMap (𝓞 (CyclotomicField m ℚ)) _ a = (N : _) ^ r * (qO (gens j)).2 cl))
    (C : Type) [AddCommGroup C] [Module (CyclotomicField m ℚ) C]
    (cM :
      let K := CyclotomicField m ℚ
      letI := awayIntegersModule N toBase ℒ_O
      (K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤)) →ₗ[K] C)
    (diaK :
      let K := CyclotomicField m ℚ
      letI := awayIntegersModule N toBase ℒ_O
      idealsPrimeTo (narrowRayModulus 𝔫) →
        (K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤)) →ₗ[K] (K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤)))
    (galL : Gal(CyclotomicField m ℚ/ℚ) → Γ(ℒ_O.obj, ⊤) →+ Γ(ℒ_O.obj, ⊤))
    (hgal_smul :
      let K := CyclotomicField m ℚ
      letI := awayIntegersModule N toBase ℒ_O
      ∀ (σ : Gal(K/ℚ)) (a : 𝓞 K) (l : Γ(ℒ_O.obj, ⊤)),
        galL σ (a • l) = ringOfIntegersAlgEquiv σ a • galL σ l)
    (hgal_qO : ∀ (σ : Gal(CyclotomicField m ℚ/ℚ)) (l : Γ(ℒ_O.obj, ⊤)),
      qO (galL σ l) = QExpansion.map (galAwayEquiv N σ).toRingHom (qO l))
    (hgal_cusp :
      let K := CyclotomicField m ℚ
      letI := awayIntegersModule N toBase ℒ_O
      ∀ (σ : Gal(K/ℚ)) (x : K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤)),
        x ∈ cM.ker → tensorGalAct galL hgal_smul σ x ∈ cM.ker)
    (hgal_diamond :
      let K := CyclotomicField m ℚ
      letI := awayIntegersModule N toBase ℒ_O
      ∀ (σ : Gal(K/ℚ)) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (x : K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤)),
        diaK 𝔞 (tensorGalAct galL hgal_smul σ x) =
          tensorGalAct galL hgal_smul σ (diaK 𝔞 x))
    (G :
      let K := CyclotomicField m ℚ
      letI := awayIntegersModule N toBase ℒ_O
      RouteCppGAGAPkg P p k 𝔫 (ℂ ⊗[K] (K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤))))
    (hG_qExp :
      let K := CyclotomicField m ℚ
      let O_N := Localization.Away (N : 𝓞 K)
      letI : Y_O.Over (Spec (.of O_N)) := ⟨toBase⟩
      letI : Module O_N Γ(ℒ_O.obj, ⊤) := Scheme.Modules.sectionsBaseModule O_N ℒ_O.obj ⊤
      letI := awayIntegersModule N toBase ℒ_O
      let qL : Γ(ℒ_O.obj, ⊤) →ₗ[𝓞 K] QExpansion F K :=
        { toFun := fun l ↦ QExpansion.map (awayLift (m := m) N hN) (qO l)
          map_add' := fun l₁ l₂ ↦ by ext 𝔪 <;> simp [qO.map_add, map_add]
          map_smul' := fun a l ↦ by
            change QExpansion.map (awayLift (m := m) N hN)
                (qO ((algebraMap (𝓞 K) O_N a) • l)) =
              a • QExpansion.map (awayLift (m := m) N hN) (qO l)
            rw [qO.map_smul]
            have hsm : QExpansion.map (awayLift (m := m) N hN) (algebraMap (𝓞 K) O_N a • qO l) =
                awayLift (m := m) N hN (algebraMap (𝓞 K) O_N a) •
                  QExpansion.map (awayLift (m := m) N hN) (qO l) :=
              (QExpansion.mapSemilinear (F := F) (awayLift (m := m) N hN)).map_smulₛₗ
                (algebraMap (𝓞 K) O_N a) (qO l)
            change QExpansion.map (awayLift (m := m) N hN) (algebraMap (𝓞 K) O_N a • qO l) =
              a • QExpansion.map (awayLift (m := m) N hN) (qO l)
            rw [hsm, awayLift_algebraMap, algebraMap_smul] }
      ∀ (c : ℂ) (x : K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤)),
        G.algQExp (c ⊗ₜ[K] x) = c • QExpansion.map (algebraMap K ℂ) (qExpTensorMap qL x))
    (hG_dia :
      let K := CyclotomicField m ℚ
      letI := awayIntegersModule N toBase ℒ_O
      ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (x : K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤)),
        G.algDiamond 𝔞 (1 ⊗ₜ[K] x) = 1 ⊗ₜ[K] diaK 𝔞 x)
    (hG_cusp_fwd :
      let K := CyclotomicField m ℚ
      letI := awayIntegersModule N toBase ℒ_O
      ∀ z : ℂ ⊗[K] (K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤)),
        (∀ 𝒜 : CuspRep F, G.algNormConst 𝒜 z = 0) → LinearMap.lTensor ℂ cM z = 0)
    (hG_cusp_bwd :
      let K := CyclotomicField m ℚ
      letI := awayIntegersModule N toBase ℒ_O
      ∀ x ∈ cM.ker, ∀ 𝒜 : CuspRep F, G.algNormConst 𝒜 (1 ⊗ₜ[K] x) = 0) :
    RMCyclotomicMinCompactData P k 𝔫 m where
  N := N; hN := hN; Y_O := Y_O; toBase := toBase; ℒ_O := ℒ_O
  qO := qO; hqO_inj := hqO_inj; d := d; gens := gens; hgens_span := hgens_span
  hgens_bdd := hgens_bdd; C := C; cM := cM
  an := G.equiv.toLinearMap
  han_surj := G.equiv.surjective
  han_qExp := fun c x ↦ by
    change qExp P k (G.equiv (c ⊗ₜ[CyclotomicField m ℚ] x)).1 = _
    rw [G.equiv_qExp]; exact hG_qExp c x
  han_cusp := fun z hz ↦ hG_cusp_fwd z fun 𝒜 ↦ by
    rw [← G.equiv_normConst z 𝒜]
    exact ((allCuspNormConstPkg P p k 𝔫).mem_cuspForms_iff_forall_normConstTerm (G.equiv z).2).mp hz 𝒜
  hker_cusp := fun x hx ↦
    ((allCuspNormConstPkg P p k 𝔫).mem_cuspForms_iff_forall_normConstTerm (G.equiv _).2).mpr fun 𝒜 ↦ by
      rw [G.equiv_normConst]; exact hG_cusp_bwd x hx 𝒜
  diaK := diaK
  han_diamond := fun 𝔞 x ↦ by
    change diamond 𝔫 𝔞 (G.equiv (1 ⊗ₜ[CyclotomicField m ℚ] x)).1 = _
    rw [G.equiv_diamond, hG_dia 𝔞 x]; rfl
  galL := galL; hgal_smul := hgal_smul; hgal_qO := hgal_qO
  hgal_cusp := hgal_cusp; hgal_diamond := hgal_diamond

end CyclotomicBridge

end Lib.HilbertModularForms.Geometry.Engine.GAGA
