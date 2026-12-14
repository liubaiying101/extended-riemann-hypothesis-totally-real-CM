module

public import Lib.BrumerStark.Interface.HilbertModularFormInterface
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.AllCuspNormConst
public import Lib.HilbertModularForms.Geometry.Engine.RMConcreteCyclotomicModelInst
public import Lib.HilbertModularForms.Geometry.Engine.RMFlatBridgeAndShimura
public import Lib.HilbertModularForms.Silliman.Rationality.ComplexGAGAEngine
public import Lib.HilbertModularForms.Silliman.Rationality.N3GalLReciprocity
public import Lib.HilbertModularForms.Silliman.Rationality.PureGalL
public import Lib.HilbertModularForms.Silliman.Rationality.SubgroupAlgDep
public import Lib.HilbertModularForms.Silliman.Rationality.SubgroupGAGAEngine
public import Lib.HilbertModularForms.Silliman.Rationality.SubgroupInterface
import Lib.HilbertModularForms.Geometry.Engine.RMKoecherGAGAComponent
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring

/-!
# Diamond-Free Cyclotomic Rationality Descent (`IntegralLatticeFullProp` without `diaK`)

`SillimanAssembly` only consumes `IntegralLatticeFullProp` (never `HMFDiamondRatProp`), and
`RMFlatBridgeAndShimura.integralLatticeFull_and_cuspFormsOver_of_galois_model` never uses `diaK`.
This module defines `S3CyclotomicRatModelData` (stripping `diaK`, `han_diamond`, and `hgal_diamond`
completely) and discharges `IntegralLatticeFull P k 𝔫` and `IntegralLatticeFullProp` directly.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  NumberField TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TensorProduct
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.GAGA
open scoped Classical Matrix nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality

section RatModelDescent

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Diamond-free `S3` cyclotomic `O_N = ℤ[1/N, ζ_m]` model combining Spike 5 §3's pure `σ ⊗ id`
`galL` on `K₁(𝔫)`-invariants with componentwise subgroup models `S3SubgroupModelData (Γalg c) k`
for the exact invariance groups `Γalg c ≤ Gamma P 𝔫 c` of the uniformisations (sufficient for
`IntegralLatticeFullProp` without any diamond operators `diaK`; the descent from `Γalg c` to
`Gamma P 𝔫 c` is by invariants). -/
structure S3CyclotomicRatModelData (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (m : ℕ) [NeZero m] [Algebra (CyclotomicField m ℚ) ℂ] : Type 2 where
  N : ℕ
  hN : N ≠ 0
  Y_O : Scheme.{0}
  toBase : Y_O ⟶ Spec (.of (CycAway m N))
  ℒ_O : InvertibleSheaf Y_O
  qO :
    letI : Y_O.Over (Spec (.of (CycAway m N))) := ⟨toBase⟩
    letI : Module (CycAway m N) Γ(ℒ_O.obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule (CycAway m N) ℒ_O.obj ⊤
    Γ(ℒ_O.obj, ⊤) →ₗ[CycAway m N] QExpansion F (CycAway m N)
  hqO_inj : Function.Injective qO
  d : ℕ
  gens : Fin d → Γ(ℒ_O.obj, ⊤)
  hgens_span :
    letI : Y_O.Over (Spec (.of (CycAway m N))) := ⟨toBase⟩
    letI : Module (CycAway m N) Γ(ℒ_O.obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule (CycAway m N) ℒ_O.obj ⊤
    Submodule.span (CycAway m N) (Set.range gens) = ⊤
  hgens_bdd : ∀ j : Fin d, ∃ r : ℕ,
    (∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ a : 𝓞 (CyclotomicField m ℚ),
      algebraMap (𝓞 (CyclotomicField m ℚ)) _ a = (N : _) ^ r * (qO (gens j)).1 𝔪) ∧
    (∀ cl : NarrowClassGroup F, ∃ a : 𝓞 (CyclotomicField m ℚ),
      algebraMap (𝓞 (CyclotomicField m ℚ)) _ a = (N : _) ^ r * (qO (gens j)).2 cl)
  C : Type
  [instAddC : AddCommGroup C]
  [instModC : Module (CyclotomicField m ℚ) C]
  cM :
    let K := CyclotomicField m ℚ
    letI := awayIntegersModule N toBase ℒ_O
    (K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤)) →ₗ[K] C
  galL : Gal(CyclotomicField m ℚ/ℚ) → Γ(ℒ_O.obj, ⊤) →+ Γ(ℒ_O.obj, ⊤)
  hgal_smul :
    let K := CyclotomicField m ℚ
    letI := awayIntegersModule N toBase ℒ_O
    ∀ (σ : Gal(K/ℚ)) (a : 𝓞 K) (l : Γ(ℒ_O.obj, ⊤)),
      galL σ (a • l) = ringOfIntegersAlgEquiv σ a • galL σ l
  hgal_qO : ∀ (σ : Gal(CyclotomicField m ℚ/ℚ)) (l : Γ(ℒ_O.obj, ⊤)),
    qO (galL σ l) = QExpansion.map (galAwayEquiv N σ).toRingHom (qO l)
  hgal_cusp :
    let K := CyclotomicField m ℚ
    letI := awayIntegersModule N toBase ℒ_O
    ∀ (σ : Gal(K/ℚ)) (x : K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤)),
      x ∈ cM.ker → tensorGalAct galL hgal_smul σ x ∈ cM.ker
  anComp :
    let K := CyclotomicField m ℚ
    letI := awayIntegersModule N toBase ℒ_O
    (ℂ ⊗[K] (K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤))) →ₗ[ℂ] (NarrowClassGroup F → HilbertHalfSpace F → ℂ)
  anComp_holo : ∀ s c, IsHolomorphic (anComp s c)
  anComp_gamma : ∀ s c, ∀ γ ∈ Gamma P 𝔫 c, slash k γ (anComp s c) = anComp s c
  anComp_injective : Function.Injective anComp
  Γalg : NarrowClassGroup F → Subgroup (GL (Fin 2) F)
  hΓalg : ∀ c, Γalg c ≤ Gamma P 𝔫 c
  hgrowth : ∀ c, HasSubpolyGrowth (Γalg c)
  models : ∀ c : NarrowClassGroup F, S3SubgroupModelData (Γalg c) k
  liftComp :
    let K := CyclotomicField m ℚ
    letI := awayIntegersModule N toBase ℒ_O
    (∀ c : NarrowClassGroup F,
      {x : Γ((models c).ℒ.obj, ⊤) //
        ∀ γ ∈ Gamma P 𝔫 c, slash k γ ((models c).an x).1 = ((models c).an x).1}) →
    ℂ ⊗[K] (K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤))
  anComp_liftComp : ∀ x c, anComp (liftComp x) c = ((models c).an (x c).1).1
  hqExp_comp :
    let K := CyclotomicField m ℚ
    letI : Y_O.Over (Spec (.of (CycAway m N))) := ⟨toBase⟩
    letI : Module (CycAway m N) Γ(ℒ_O.obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule (CycAway m N) ℒ_O.obj ⊤
    letI := awayIntegersModule N toBase ℒ_O
    ∀ (c : ℂ) (l : Γ(ℒ_O.obj, ⊤)),
      qExp P k (ofComponents P k 𝔫 (anComp (c ⊗ₜ[K] (1 ⊗ₜ[𝓞 K] l)))) =
        c • QExpansion.map ((algebraMap K ℂ).comp (awayLift (m := m) N hN)) (qO l)
  hcusp_fwd :
    let K := CyclotomicField m ℚ
    letI := awayIntegersModule N toBase ℒ_O
    ∀ z : ℂ ⊗[K] (K ⊗[𝓞 K] Γ(ℒ_O.obj, ⊤)),
      (∀ 𝒜 : CuspRep F, normConstTerm P k 𝔫 (ofComponents P k 𝔫 (anComp z)) 𝒜 = 0) →
        LinearMap.lTensor ℂ cM z = 0
  hcusp_bwd :
    let K := CyclotomicField m ℚ
    letI := awayIntegersModule N toBase ℒ_O
    ∀ x ∈ cM.ker, ∀ 𝒜 : CuspRep F,
      normConstTerm P k 𝔫 (ofComponents P k 𝔫 (anComp (1 ⊗ₜ[K] x))) 𝒜 = 0

attribute [instance] S3CyclotomicRatModelData.instAddC S3CyclotomicRatModelData.instModC

/-- **Diamond-free Clause 1 (`2 ≤ [F : ℚ]`):** any `S3CyclotomicRatModelData` directly proves
`IntegralLatticeFull P k 𝔫 ∧ qExpImage P k (CuspForms k (K1 𝔫)) ≤ cuspFormsOver P k (K1 𝔫) ℂ`
without requiring any diamond operator `diaK`. -/
theorem clause1_of_s3RatModel (hF : 2 ≤ Module.finrank ℚ F)
    {P : PolarizationData F} {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {m : ℕ} [NeZero m]
    [Algebra (CyclotomicField m ℚ) ℂ]
    (D : S3CyclotomicRatModelData P k 𝔫 m) :
    IntegralLatticeFull P k 𝔫 ∧
      qExpImage P k (CuspForms k (K1 𝔫)) ≤ cuspFormsOver P k (K1 𝔫) ℂ := by
  let K := CyclotomicField m ℚ
  let O_N := CycAway m D.N
  let _ : D.Y_O.Over (Spec (.of O_N)) := ⟨D.toBase⟩
  let _ : Module O_N Γ(D.ℒ_O.obj, ⊤) :=
    Scheme.Modules.sectionsBaseModule O_N D.ℒ_O.obj ⊤
  let _ : Module (𝓞 K) Γ(D.ℒ_O.obj, ⊤) := awayIntegersModule D.N D.toBase D.ℒ_O
  let qL : Γ(D.ℒ_O.obj, ⊤) →ₗ[𝓞 K] QExpansion F K :=
    { toFun := fun l ↦ QExpansion.map (awayLift (m := m) D.N D.hN) (D.qO l)
      map_add' := fun l₁ l₂ ↦ by ext 𝔪 <;> simp [D.qO.map_add, map_add]
      map_smul' := fun a l ↦ by
        change QExpansion.map (awayLift (m := m) D.N D.hN)
            (D.qO ((algebraMap (𝓞 K) (CycAway m D.N) a) • l)) =
          a • QExpansion.map (awayLift (m := m) D.N D.hN) (D.qO l)
        rw [D.qO.map_smul]
        have hsm : QExpansion.map (awayLift (m := m) D.N D.hN)
              (algebraMap (𝓞 K) (CycAway m D.N) a • D.qO l) =
            awayLift (m := m) D.N D.hN (algebraMap (𝓞 K) (CycAway m D.N) a) •
              QExpansion.map (awayLift (m := m) D.N D.hN) (D.qO l) :=
          (QExpansion.mapSemilinear (F := F) (awayLift (m := m) D.N D.hN)).map_smulₛₗ
            (algebraMap (𝓞 K) (CycAway m D.N) a) (D.qO l)
        change QExpansion.map (awayLift (m := m) D.N D.hN)
            (algebraMap (𝓞 K) (CycAway m D.N) a • D.qO l) = _
        rw [hsm, awayLift_algebraMap, algebraMap_smul] }
  let qM : (K ⊗[𝓞 K] Γ(D.ℒ_O.obj, ⊤)) →ₗ[K] QExpansion F K := qExpTensorMap qL
  let an : (ℂ ⊗[K] (K ⊗[𝓞 K] Γ(D.ℒ_O.obj, ⊤))) →ₗ[ℂ] ModularForms (F := F) k (K1 𝔫) :=
    { toFun := fun s ↦
        ⟨ofComponents P k 𝔫 (D.anComp s),
          ofComponents_mem_ModularForms P (D.anComp_gamma s) (D.anComp_holo s)
            fun c ↦ koecher_isBigO_slash_of_Gamma hF P (D.anComp_holo s c) (D.anComp_gamma s c)⟩
      map_add' := fun s₁ s₂ ↦ Subtype.ext <| by ext z g; simp [ofComponents, map_add, slash]; ring
      map_smul' := fun a s ↦ Subtype.ext <| by ext z g; simp [ofComponents, map_smul, slash]; ring }
  have han_surj : Function.Surjective an := fun f ↦ by
    let φc := modularFormsEquivClassicalComponents P k 𝔫 f
    choose eqv heqv using fun c : NarrowClassGroup F ↦
      exists_subgroupGAGA_equiv (D.hgrowth c) (D.models c)
    have hinvG (c : NarrowClassGroup F) :
        ∀ γ ∈ Gamma P 𝔫 c, slash k γ (φc c).1 = (φc c).1 :=
      ((mem_classicalSubgroupForms_iff (Γ := Gamma P 𝔫 c)).mp (φc c).2).1
    let inv (c : NarrowClassGroup F) : ClassicalSubgroupForms (D.Γalg c) k :=
      ⟨(φc c).1, classicalSubgroupForms_anti (D.hΓalg c) k (φc c).2⟩
    let x : ∀ c : NarrowClassGroup F,
        {u : Γ((D.models c).ℒ.obj, ⊤) //
          ∀ γ ∈ Gamma P 𝔫 c, slash k γ ((D.models c).an u).1 = ((D.models c).an u).1} :=
      fun c ↦ ⟨(eqv c).symm (inv c), fun γ hγ ↦ by
        have han_c : ((D.models c).an ((eqv c).symm (inv c))).1 = (inv c).1 := by
          rw [← heqv c, (eqv c).apply_symm_apply]
        rw [han_c]; exact hinvG c γ hγ⟩
    refine ⟨D.liftComp x, Subtype.ext ?_⟩
    apply component_injective P k 𝔫 (an (D.liftComp x)).2 f.2
    ext c z
    have hc1 : component P c (an (D.liftComp x)).1 = D.anComp (D.liftComp x) c :=
      component_ofComponents P (fun c' _ hγ ↦ D.anComp_gamma (D.liftComp x) c' _ hγ) c
    have hc2 : D.anComp (D.liftComp x) c = (inv c).1 := by
      rw [D.anComp_liftComp x c, ← heqv c, (eqv c).apply_symm_apply]
    dsimp only; rw [hc1, hc2]; rfl
  have hbdd_nat : ∀ l : Γ(D.ℒ_O.obj, ⊤), ∃ r : ℕ,
      (∀ 𝔪 : (Ideal (𝓞 F))⁰, ∃ a : 𝓞 K, (a : K) = (D.N : K) ^ r * (qL l).1 𝔪) ∧
      (∀ cl : NarrowClassGroup F, ∃ a : 𝓞 K, (a : K) = (D.N : K) ^ r * (qL l).2 cl) := fun l ↦ by
    have hl_mem : l ∈ Submodule.span O_N (Set.range D.gens) := by rw [D.hgens_span]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun O_N).mp hl_mem
    have hcr : ∀ j : Fin D.d, ∃ s : ℕ, ∃ a : 𝓞 K,
        algebraMap (𝓞 K) O_N a = (D.N : O_N) ^ s * c j := fun j ↦ by
      obtain ⟨s, a, ha⟩ := IsLocalization.Away.surj (D.N : 𝓞 K) (c j)
      exact ⟨s, a, by simpa [map_natCast, mul_comm] using ha.symm⟩
    let s_max : ℕ := Finset.univ.sup fun j ↦ (hcr j).choose
    let r_max : ℕ := Finset.univ.sup fun j ↦ (D.hgens_bdd j).choose
    have hclear : ∀ (comp : QExpansion F O_N →+ O_N)
        (hcomp_smul : ∀ (a : O_N) x, comp (a • x) = a * comp x)
        (hbd : ∀ j, ∃ a : 𝓞 K, algebraMap (𝓞 K) O_N a =
          (D.N : O_N) ^ (D.hgens_bdd j).choose * comp (D.qO (D.gens j))),
        ∃ a : 𝓞 K, (a : K) = (D.N : K) ^ (s_max + r_max) *
          awayLift (m := m) D.N D.hN (comp (D.qO l)) := fun comp hcomp_smul hbd ↦ by
      refine ⟨∑ j : Fin D.d, (D.N : 𝓞 K) ^ (s_max - (hcr j).choose) * (hcr j).choose_spec.choose *
          (D.N : 𝓞 K) ^ (r_max - (D.hgens_bdd j).choose) * (hbd j).choose, ?_⟩
      push_cast; symm; rw [← hc, map_sum, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hs_le : (hcr j).choose ≤ s_max := Finset.le_sup (f := fun k ↦ (hcr k).choose) (Finset.mem_univ j)
      have hr_le : (D.hgens_bdd j).choose ≤ r_max :=
        Finset.le_sup (f := fun k ↦ (D.hgens_bdd k).choose) (Finset.mem_univ j)
      have ha1 := congrArg (awayLift (m := m) D.N D.hN) (hcr j).choose_spec.choose_spec
      have ha2 := congrArg (awayLift (m := m) D.N D.hN) (hbd j).choose_spec
      rw [awayLift_algebraMap] at ha1 ha2; simp only [map_mul, map_pow, map_natCast] at ha1 ha2
      have hpow1 : (D.N : K) ^ s_max = (D.N : K) ^ (s_max - (hcr j).choose) * (D.N : K) ^ (hcr j).choose := by
        rw [← pow_add, Nat.sub_add_cancel hs_le]
      have hpow2 : (D.N : K) ^ r_max =
          (D.N : K) ^ (r_max - (D.hgens_bdd j).choose) * (D.N : K) ^ (D.hgens_bdd j).choose := by
        rw [← pow_add, Nat.sub_add_cancel hr_le]
      rw [D.qO.map_smul, hcomp_smul, map_mul, pow_add, hpow1, hpow2]
      calc (D.N : K) ^ (s_max - (hcr j).choose) * (D.N : K) ^ (hcr j).choose *
              ((D.N : K) ^ (r_max - (D.hgens_bdd j).choose) * (D.N : K) ^ (D.hgens_bdd j).choose) *
              (awayLift (m := m) D.N D.hN (c j) * awayLift (m := m) D.N D.hN (comp (D.qO (D.gens j))))
          = (D.N : K) ^ (s_max - (hcr j).choose) *
                ((D.N : K) ^ (hcr j).choose * awayLift (m := m) D.N D.hN (c j)) *
              (D.N : K) ^ (r_max - (D.hgens_bdd j).choose) *
                ((D.N : K) ^ (D.hgens_bdd j).choose *
                  awayLift (m := m) D.N D.hN (comp (D.qO (D.gens j)))) := by ring
        _ = _ := by rw [← ha1, ← ha2]
    exact ⟨s_max + r_max,
      fun 𝔪 ↦ hclear ⟨⟨fun q ↦ q.1 𝔪, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)
        (fun j ↦ (D.hgens_bdd j).choose_spec.1 𝔪),
      fun cl ↦ hclear ⟨⟨fun q ↦ q.2 cl, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)
        (fun j ↦ (D.hgens_bdd j).choose_spec.2 cl)⟩
  have hbdd_L := hbdd_of_bounded_nat_pow (F := F) D.N D.hN qL hbdd_nat
  have han_qExp : ∀ (c : ℂ) (x : K ⊗[𝓞 K] Γ(D.ℒ_O.obj, ⊤)),
      qExp P k (an (c ⊗ₜ[K] x)).1 = c • QExpansion.map (algebraMap K ℂ) (qM x) := fun c x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul a l =>
      have hpull : c ⊗ₜ[K] (a ⊗ₜ[𝓞 K] l) = (c * algebraMap K ℂ a) ⊗ₜ[K] ((1 : K) ⊗ₜ[𝓞 K] l) := by
        calc c ⊗ₜ[K] (a ⊗ₜ[𝓞 K] l)
            = c ⊗ₜ[K] (a • ((1 : K) ⊗ₜ[𝓞 K] l)) := by
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          _ = (a • c) ⊗ₜ[K] ((1 : K) ⊗ₜ[𝓞 K] l) := TensorProduct.tmul_smul a c ((1 : K) ⊗ₜ[𝓞 K] l)
          _ = (c * algebraMap K ℂ a) ⊗ₜ[K] ((1 : K) ⊗ₜ[𝓞 K] l) := by
              rw [Algebra.smul_def, mul_comm]
      rw [hpull]
      change qExp P k (ofComponents P k 𝔫 (D.anComp ((c * algebraMap K ℂ a) ⊗ₜ[K] ((1 : K) ⊗ₜ[𝓞 K] l)))) = _
      rw [D.hqExp_comp (c * algebraMap K ℂ a) l, show qM (a ⊗ₜ[𝓞 K] l) = a • qL l from qExpTensorMap_tmul qL a l]
      ext 𝔪 <;> (simp [QExpansion.map, qL]; ring)
    | add x₁ x₂ hx₁ hx₂ =>
      have hmap_add : QExpansion.map (algebraMap K ℂ) (qM (x₁ + x₂)) =
          QExpansion.map (algebraMap K ℂ) (qM x₁) + QExpansion.map (algebraMap K ℂ) (qM x₂) := by
        rw [map_add]; ext 𝔪 <;> simp [QExpansion.map]
      rw [tmul_add, map_add, hmap_add, smul_add]
      have hadd := (qExpLinear P k).map_add
        ⟨(an (c ⊗ₜ[K] x₁)).1, ModularForms_le_holomorphic k (K1 𝔫) (an (c ⊗ₜ[K] x₁)).2⟩
        ⟨(an (c ⊗ₜ[K] x₂)).1, ModularForms_le_holomorphic k (K1 𝔫) (an (c ⊗ₜ[K] x₂)).2⟩
      exact hadd.trans (congrArg₂ (· + ·) hx₁ hx₂)
  have hgal_qM : ∀ (σ : Gal(K/ℚ)) (x : K ⊗[𝓞 K] Γ(D.ℒ_O.obj, ⊤)),
      qM (tensorGalAct D.galL D.hgal_smul σ x) = QExpansion.map σ.toRingEquiv.toRingHom (qM x) :=
    galAct_qExp_of_qL qL D.galL D.hgal_smul fun σ l ↦ by
      ext 𝔪
      · rw [show (qL (D.galL σ l)).1 𝔪 = awayLift D.N D.hN ((D.qO (D.galL σ l)).1 𝔪) from rfl,
          congrArg (fun q ↦ q.1 𝔪) (D.hgal_qO σ l)]
        exact awayLift_galAwayEquiv D.N D.hN σ ((D.qO l).1 𝔪)
      · rw [show (qL (D.galL σ l)).2 𝔪 = awayLift D.N D.hN ((D.qO (D.galL σ l)).2 𝔪) from rfl,
          congrArg (fun q ↦ q.2 𝔪) (D.hgal_qO σ l)]
        exact awayLift_galAwayEquiv D.N D.hN σ ((D.qO l).2 𝔪)
  have : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  have : IsGalois ℚ (CyclotomicField m ℚ) :=
    IsCyclotomicExtension.isGalois {m} ℚ (CyclotomicField m ℚ)
  refine integralLatticeFull_and_cuspFormsOver_of_galois_model P k 𝔫 qL hbdd_L qM
    (qExpTensorMap_tmul qL) D.cM an han_surj han_qExp
    (fun z hz ↦ D.hcusp_fwd z ((mem_cuspForms_iff_forall_normConstTerm P (an z).2).mp hz)) ?_ ?_
  · intro x σ
    refine ⟨⟨(an (1 ⊗ₜ[K] tensorGalAct D.galL D.hgal_smul σ x)).1,
      ModularForms_le_holomorphic k (K1 𝔫) (an (1 ⊗ₜ[K] tensorGalAct D.galL D.hgal_smul σ x)).2⟩,
      (an (1 ⊗ₜ[K] tensorGalAct D.galL D.hgal_smul σ x)).2, ?_⟩
    change qExp P k (an (1 ⊗ₜ[K] tensorGalAct D.galL D.hgal_smul σ x)).1 = _
    rw [han_qExp 1 _, one_smul, hgal_qM σ x, ← QExpansion.map_comp]
  · intro x hx σ
    have hc : (an (1 ⊗ₜ[K] tensorGalAct D.galL D.hgal_smul σ x)).1 ∈ CuspForms k (K1 𝔫) :=
      (mem_cuspForms_iff_forall_normConstTerm P (an _).2).mpr fun 𝒜 ↦
        D.hcusp_bwd _ (D.hgal_cusp σ x hx) 𝒜
    refine ⟨⟨(an (1 ⊗ₜ[K] tensorGalAct D.galL D.hgal_smul σ x)).1,
      ModularForms_le_holomorphic k (K1 𝔫) (CuspForms_le_ModularForms k (K1 𝔫) hc)⟩, hc, ?_⟩
    change qExp P k (an (1 ⊗ₜ[K] tensorGalAct D.galL D.hgal_smul σ x)).1 = _
    rw [han_qExp 1 _, one_smul, hgal_qM σ x, ← QExpansion.map_comp]

/-- **Diamond-free `S3` Assembly (`g ≥ 2` → `IntegralLatticeFullFor C`):**
discharges `Lib.BrumerStark.IntegralLatticeFullFor C` for any base-field class `C` whose totally
real members satisfy `2 ≤ [F : ℚ]`, without requiring any diamond operator `diaK`. -/
theorem integralLatticeFullFor_of_s3RatModels (C : BaseFieldClass)
    (hge2 : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
      C.pred F → 2 ≤ Module.finrank ℚ F)
    (hModels : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
      2 ≤ Module.finrank ℚ F →
      ∀ (P : PolarizationData F) (k : ℤ), 2 ≤ k → ∀ (𝔫 : (Ideal (𝓞 F))⁰),
        ∃ (m : ℕ) (_ : NeZero m) (_ : Algebra (CyclotomicField m ℚ) ℂ),
          Nonempty (S3CyclotomicRatModelData P k 𝔫 m)) :
    Lib.BrumerStark.IntegralLatticeFullFor C := by
  intro F _ _ _ hC P k hk 𝔫
  have hF : 2 ≤ Module.finrank ℚ F := hge2 F hC
  obtain ⟨m, _, _, ⟨D⟩⟩ := hModels F hF P k hk 𝔫
  exact clause1_of_s3RatModel hF D

end RatModelDescent

end Lib.HilbertModularForms.Silliman.Rationality
