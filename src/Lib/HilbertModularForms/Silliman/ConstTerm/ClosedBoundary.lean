module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ProjectiveQuotientBaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.TypeStar

/-!
# Closed Cusp Boundary Subscheme `iBdry_O : Spec A_O ↪ Y_O` from `G_dia`-Invariant `O`-Sections

Given any projective scheme `Y_O ⟶ Spec O` over a DVR `O` (via a closed immersion
`j : Y_O ⟶ New.ProjSpace T ⨯ Spec O`) and a `NarrowRayClassGroup 𝔫`-invariant family of
`O`-sections `sec : CuspPUnramFin p 𝔫 → (Spec O ⟶ Y_O)` (such as the images on `Y_base` of the
`p`-unramified cusp sections):
1. `finite_primeSpectrum_of_dvr`: `PrimeSpectrum O` is finite for any DVR `O`, so the union
   `⋃ c, Set.range (sec c)` is finite and lies in a single affine open `U ⊆ Y_O` via
   `Scheme.exists_isAffineOpen_superset_of_isProjectiveOver`.
2. `S7ClosedBoundaryO` & `mkClosedBoundaryOfSections`: constructs `A_O ⊆ (CuspPUnramFin p 𝔫 → O)`
   (`Module.Finite O A_O`, `IsNoetherianRing A_O`), closed immersion `iBdry_O : Spec A_O ↪ Y_O`
   over `Spec O`, injective `G_dia`-invariant `σ_O : A_O →ₐ[O] (CuspPUnramFin p 𝔫 → O)` factoring
   every `sec c`, and exact point-range characterization
   `Set.range iBdry_O.base = ⋃ c, Set.range (sec c).base` (valid even if distinct cusp orbits meet
   modulo `p`).
3. `S7ClosedBoundaryO.σ_cusp` & `hσ_cusp_dia`: base-changed `G_dia`-invariant cusp algebra hom
   `bdryExtRing O A_O R' →ₐ[R'] (CuspPUnramFin p 𝔫 → R')`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Limits
  NumberField TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

attribute [local instance] instAlgebra_R'_bdryExtRing

section PrimeSpectrumHelpers

/-- Every prime ideal of a DVR is either `⊥` or `IsLocalRing.maximalIdeal O`, so `PrimeSpectrum O`
is finite. -/
theorem finite_primeSpectrum_of_dvr (O : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] : Finite (PrimeSpectrum O) := by
  classical
  refine Finite.of_injective (fun q : PrimeSpectrum O ↦ decide (q.asIdeal = ⊥)) fun q₁ q₂ h ↦ ?_
  ext1
  have hbot : q₁.asIdeal = ⊥ ↔ q₂.asIdeal = ⊥ := by simpa using h
  by_cases h1 : q₁.asIdeal = ⊥
  · exact h1.trans (hbot.mp h1).symm
  · have h2 : q₂.asIdeal ≠ ⊥ := mt hbot.mpr h1
    rw [IsLocalRing.eq_maximalIdeal (q₁.isPrime.isMaximal h1),
      IsLocalRing.eq_maximalIdeal (q₂.isPrime.isMaximal h2)]

/-- Every prime ideal of a finite product `ι → O` is the pullback of a prime ideal of `O` along some
coordinate projection `Pi.evalRingHom _ i`. -/
theorem exists_comap_evalRingHom_eq_of_finite {ι O : Type*} [Finite ι] [CommRing O]
    (q : PrimeSpectrum (ι → O)) :
    ∃ (i : ι) (p : PrimeSpectrum O), PrimeSpectrum.comap (Pi.evalRingHom (fun _ : ι ↦ O) i) p = q := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hsum : (∑ i : ι, Pi.single i (1 : O)) = 1 := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hex : ∃ i : ι, Pi.single i (1 : O) ∉ q.asIdeal := by
    by_contra hall
    push Not at hall
    exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (hsum ▸ Ideal.sum_mem _ fun i _ ↦ hall i))
  obtain ⟨i, hi⟩ := hex
  have hker : RingHom.ker (Pi.evalRingHom (fun _ : ι ↦ O) i) ≤ q.asIdeal := by
    intro f hf
    have hmul : f * Pi.single i (1 : O) = 0 := by
      ext j
      by_cases hj : j = i
      · subst hj; simpa [RingHom.mem_ker] using hf
      · simp [hj]
    exact (q.isPrime.mem_or_mem (hmul ▸ q.asIdeal.zero_mem)).resolve_right hi
  have hsurj : Function.Surjective (Pi.evalRingHom (fun _ : ι ↦ O) i) :=
    fun a ↦ ⟨fun _ ↦ a, rfl⟩
  let P : Ideal O := q.asIdeal.map (Pi.evalRingHom (fun _ : ι ↦ O) i)
  have hcomap : P.comap (Pi.evalRingHom (fun _ : ι ↦ O) i) = q.asIdeal := by
    apply le_antisymm
    · intro f hf
      rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective _ hsurj] at hf
      obtain ⟨g, hg, hgf⟩ := hf
      have hsub : f - g ∈ RingHom.ker (Pi.evalRingHom (fun _ : ι ↦ O) i) := by
        rw [RingHom.mem_ker, map_sub, hgf, sub_self]
      simpa using q.asIdeal.add_mem (hker hsub) hg
    · exact Ideal.le_comap_map
  have hP_prime : P.IsPrime := by
    refine ⟨fun htop ↦ q.isPrime.ne_top ?_, fun {a b} hab ↦ ?_⟩
    · rw [← hcomap, htop]; exact Ideal.comap_top
    · obtain ⟨fa, rfl⟩ := hsurj a
      obtain ⟨fb, rfl⟩ := hsurj b
      have hmem : fa * fb ∈ q.asIdeal := by
        rw [← hcomap, Ideal.mem_comap, map_mul]; exact hab
      exact (q.isPrime.mem_or_mem hmem).imp (Ideal.mem_map_of_mem _) (Ideal.mem_map_of_mem _)
  exact ⟨i, ⟨P, hP_prime⟩, PrimeSpectrum.ext hcomap⟩

end PrimeSpectrumHelpers

section ClosedBoundaryBuilder

variable {F : Type} [Field F] [NumberField F]

/-- Closed boundary subscheme `iBdry_O : Spec A_O ↪ Y_O` over a DVR `O` built from `G_dia`-invariant
`O`-sections `sec : CuspPUnramFin p 𝔫 → (Spec O ⟶ Y_O)`. -/
structure S7ClosedBoundaryO (O : Type) [CommRing O] {Y_O : Scheme.{0}}
    (s_O : Y_O ⟶ Spec (.of O)) (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)) : Type 1 where
  A_O : Type
  [instCommRingAO : CommRing A_O]
  [instNoethAO : IsNoetherianRing A_O]
  [instAlgAO : Algebra O A_O]
  [instFinAO : Module.Finite O A_O]
  iBdry_O : Spec (.of A_O) ⟶ Y_O
  [instClosedBdryO : IsClosedImmersion iBdry_O]
  hiBdry_O : iBdry_O ≫ s_O = Spec.map (CommRingCat.ofHom (algebraMap O A_O))
  σ_O : A_O →ₐ[O] (CuspPUnramFin p 𝔫 → O)
  hσ_O_inj : Function.Injective σ_O
  hσ_O_dia : ∀ (a : A_O) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
    (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
    σ_O a ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ =
      σ_O a ⟨mkAdelicCusp 𝔫 g, hg⟩
  hsec_factor : ∀ c : CuspPUnramFin p 𝔫,
    Spec.map (CommRingCat.ofHom ((Pi.evalRingHom (fun _ : CuspPUnramFin p 𝔫 ↦ O) c).comp
      σ_O.toRingHom)) ≫ iBdry_O = sec c
  hrange_iBdry_O : Set.range iBdry_O.base = ⋃ c : CuspPUnramFin p 𝔫, Set.range (sec c).base

attribute [instance] S7ClosedBoundaryO.instCommRingAO S7ClosedBoundaryO.instNoethAO
  S7ClosedBoundaryO.instAlgAO S7ClosedBoundaryO.instFinAO S7ClosedBoundaryO.instClosedBdryO

def bdryLiftLeft {O : Type} [CommRing O] {Y_O : Scheme.{0}}
    {s_O : Y_O ⟶ Spec (.of O)} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec)
    (R' : Type) [CommRing R'] [Algebra O R'] :
    CB.A_O →ₐ[O] (CuspPUnramFin p 𝔫 → R') where
  toFun a c := algebraMap O R' (CB.σ_O a c)
  map_one' := funext fun c ↦ by simp
  map_mul' a b := funext fun c ↦ by simp
  map_zero' := funext fun c ↦ by simp
  map_add' a b := funext fun c ↦ by simp
  commutes' o := funext fun c ↦ by simp

def bdryLiftRight {O : Type} [CommRing O] {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (R' : Type) [CommRing R'] [Algebra O R'] :
    R' →ₐ[O] (CuspPUnramFin p 𝔫 → R') where
  toFun r _ := r
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Base-changed `G_dia`-invariant cusp algebra hom `A_O ⊗[O] R' →ₐ[R'] (CuspPUnramFin p 𝔫 → R')`. -/
def S7ClosedBoundaryO.σ_cusp {O : Type} [CommRing O] {Y_O : Scheme.{0}}
    {s_O : Y_O ⟶ Spec (.of O)} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec)
    (R' : Type) [CommRing R'] [Algebra O R'] :
    bdryExtRing O CB.A_O R' →ₐ[R'] (CuspPUnramFin p 𝔫 → R') :=
  let liftO : CB.A_O ⊗[O] R' →ₐ[O] (CuspPUnramFin p 𝔫 → R') :=
    Algebra.TensorProduct.lift (bdryLiftLeft CB R') (bdryLiftRight (F := F) (p := p) (𝔫 := 𝔫) R')
      fun _ _ ↦ Commute.all _ _
  { toRingHom := liftO.toRingHom
    commutes' := fun r ↦ by
      change Algebra.TensorProduct.lift (bdryLiftLeft CB R')
        (bdryLiftRight (F := F) (p := p) (𝔫 := 𝔫) R') (fun _ _ ↦ Commute.all _ _)
        ((1 : CB.A_O) ⊗ₜ[O] r) = algebraMap R' (CuspPUnramFin p 𝔫 → R') r
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl }

theorem S7ClosedBoundaryO.σ_cusp_tmul {O : Type} [CommRing O] {Y_O : Scheme.{0}}
    {s_O : Y_O ⟶ Spec (.of O)} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec)
    (R' : Type) [CommRing R'] [Algebra O R'] (a : CB.A_O) (r : R') (c : CuspPUnramFin p 𝔫) :
    CB.σ_cusp R' (a ⊗ₜ[O] r) c = algebraMap O R' (CB.σ_O a c) * r := by
  have h := Algebra.TensorProduct.lift_tmul (bdryLiftLeft CB R')
    (bdryLiftRight (O := O) (F := F) (p := p) (𝔫 := 𝔫) R') (fun _ _ ↦ Commute.all _ _) a r
  exact congrFun h c

theorem S7ClosedBoundaryO.hσ_cusp_dia {O : Type} [CommRing O] {Y_O : Scheme.{0}}
    {s_O : Y_O ⟶ Spec (.of O)} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec)
    (R' : Type) [CommRing R'] [Algebra O R'] (a : bdryExtRing O CB.A_O R')
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
    (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫) :
    CB.σ_cusp R' a ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ =
      CB.σ_cusp R' a ⟨mkAdelicCusp 𝔫 g, hg⟩ := by
  induction a using TensorProduct.inductionOn with
  | tmul a₀ r =>
    simp only [S7ClosedBoundaryO.σ_cusp_tmul, CB.hσ_O_dia a₀ 𝔞 g hg hg']
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, hx, hy]

/-- Unconditional construction of `S7ClosedBoundaryO` on any projective scheme `Y_O` over a DVR `O`
from a `G_dia`-invariant family of `O`-sections `sec : CuspPUnramFin p 𝔫 → (Spec O ⟶ Y_O)`. -/
def mkClosedBoundaryOfSections {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {Y_O : Scheme.{0}} {s_O : Y_O ⟶ Spec (.of O)}
    {T : Type} [Finite T] (j : Y_O ⟶ New.ProjSpace T ⨯ Spec (.of O)) [IsClosedImmersion j]
    (hj_snd : j ≫ Limits.prod.snd = s_O)
    {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} [Finite (CuspPUnramFin p 𝔫)]
    (sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O))
    (hsec_over : ∀ c, sec c ≫ s_O = 𝟙 (Spec (.of O)))
    (hsec_dia : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
      (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
      (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
      sec ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ = sec ⟨mkAdelicCusp 𝔫 g, hg⟩) :
    S7ClosedBoundaryO O s_O p 𝔫 sec := by
  classical
  letI : Fintype T := Fintype.ofFinite T
  letI : Fintype (CuspPUnramFin p 𝔫) := Fintype.ofFinite _
  letI : Module.Finite O (T →₀ O) :=
    Module.Finite.equiv (Finsupp.linearEquivFunOnFinite O O T).symm
  letI : Y_O.Over (Spec (.of O)) := ⟨s_O⟩
  let jSym := projSymImmersionExplicit O T j
  haveI : jSym.IsOver (Spec (.of O)) := ⟨(projSymImmersionExplicit_projToSpec O T j).trans hj_snd⟩
  haveI : Y_O.IsProjectiveOver O := Scheme.IsProjectiveOver.of_isClosedImmersion O jSym
  haveI : IsProper s_O := Scheme.IsProjectiveOver.isProper O
  haveI : IsSeparated s_O := inferInstance
  haveI : Finite (Spec (.of O)) := finite_primeSpectrum_of_dvr O
  have hS_fin : (⋃ c : CuspPUnramFin p 𝔫, Set.range (sec c).base).Finite :=
    Set.finite_iUnion fun c ↦ Set.finite_range (sec c).base
  have hexU := Y_O.exists_isAffineOpen_superset_of_isProjectiveOver O (W := ⊤) hS_fin
    (Set.subset_univ _)
  let U : Y_O.Opens := hexU.choose
  have hU : IsAffineOpen U := hexU.choose_spec.1
  have hSU : (⋃ c : CuspPUnramFin p 𝔫, Set.range (sec c).base) ⊆ (U : Set Y_O) :=
    hexU.choose_spec.2.1
  let algO_hom : CommRingCat.of O ⟶ Γ(Y_O, U) := Spec.preimage (hU.fromSpec ≫ s_O)
  have halgO_spec : Spec.map algO_hom = hU.fromSpec ≫ s_O := Spec.map_preimage _
  letI : Algebra O Γ(Y_O, U) := algO_hom.hom.toAlgebra
  let secU (c : CuspPUnramFin p 𝔫) : Spec (.of O) ⟶ U.toScheme :=
    IsOpenImmersion.lift U.ι (sec c) (by
      rw [Scheme.Opens.range_ι]
      exact (Set.subset_iUnion (fun c' : CuspPUnramFin p 𝔫 ↦ Set.range (sec c').base) c).trans hSU)
  have hsecU_fac (c : CuspPUnramFin p 𝔫) : secU c ≫ U.ι = sec c :=
    IsOpenImmersion.lift_fac _ _ _
  let φ_hom (c : CuspPUnramFin p 𝔫) : Γ(Y_O, U) ⟶ CommRingCat.of O :=
    Spec.preimage (secU c ≫ hU.isoSpec.hom)
  have hφ_spec (c : CuspPUnramFin p 𝔫) : Spec.map (φ_hom c) = secU c ≫ hU.isoSpec.hom :=
    Spec.map_preimage _
  have hφ_comp (c : CuspPUnramFin p 𝔫) : algO_hom ≫ φ_hom c = 𝟙 (CommRingCat.of O) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hφ_spec c, halgO_spec, Category.assoc, ← Category.assoc hU.isoSpec.hom,
      hU.isoSpec_hom_fromSpec, ← Category.assoc, hsecU_fac c, hsec_over c, Spec.map_id]
  let Φ : Γ(Y_O, U) →ₐ[O] (CuspPUnramFin p 𝔫 → O) :=
    { toFun := fun f c ↦ (φ_hom c).hom f
      map_one' := funext fun c ↦ map_one (φ_hom c).hom
      map_mul' := fun f g ↦ funext fun c ↦ map_mul (φ_hom c).hom f g
      map_zero' := funext fun c ↦ map_zero (φ_hom c).hom
      map_add' := fun f g ↦ funext fun c ↦ map_add (φ_hom c).hom f g
      commutes' := fun o ↦ funext fun c ↦ ConcreteCategory.congr_hom (hφ_comp c) o }
  let A_O : Type := Φ.range
  letI : CommRing A_O := inferInstance
  letI : Algebra O A_O := inferInstance
  haveI : Module.Finite O (CuspPUnramFin p 𝔫 → O) := inferInstance
  letI : Module.Finite O A_O :=
    Module.Finite.of_injective Φ.range.val.toLinearMap Subtype.val_injective
  letI : IsNoetherianRing A_O := Algebra.FiniteType.isNoetherianRing O A_O
  let q_hom : Γ(Y_O, U) ⟶ CommRingCat.of A_O := CommRingCat.ofHom Φ.rangeRestrict.toRingHom
  have hq_surj : Function.Surjective q_hom.hom := Φ.rangeRestrict_surjective
  haveI : IsClosedImmersion (Spec.map q_hom) :=
    IsClosedImmersion.spec_of_surjective q_hom hq_surj
  let iBdry_O : Spec (.of A_O) ⟶ Y_O := Spec.map q_hom ≫ hU.fromSpec
  have hmono_i : Mono iBdry_O := mono_comp (Spec.map q_hom) hU.fromSpec
  have hiBdry_O : iBdry_O ≫ s_O = Spec.map (CommRingCat.ofHom (algebraMap O A_O)) := by
    dsimp only [iBdry_O]
    rw [Category.assoc, ← halgO_spec, ← Spec.map_comp]
    congr 1; refine CommRingCat.hom_ext <| RingHom.ext fun o ↦ ?_
    exact Φ.rangeRestrict.commutes o
  haveI : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap O A_O))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  haveI : IsProper (iBdry_O ≫ s_O) := by rw [hiBdry_O]; infer_instance
  haveI : IsProper iBdry_O := IsProper.of_comp iBdry_O s_O
  haveI hcl_i : IsClosedImmersion iBdry_O :=
    (IsClosedImmersion.iff_isProper_and_mono iBdry_O).mpr ⟨inferInstance, hmono_i⟩
  let σ_O : A_O →ₐ[O] (CuspPUnramFin p 𝔫 → O) := Φ.range.val
  have hsecU_eq : ∀ {c₁ c₂ : CuspPUnramFin p 𝔫}, sec c₁ = sec c₂ → secU c₁ = secU c₂ := by
    intro c₁ c₂ h
    exact (cancel_mono U.ι).mp (by rw [hsecU_fac, hsecU_fac, h])
  have hφ_eq : ∀ {c₁ c₂ : CuspPUnramFin p 𝔫}, sec c₁ = sec c₂ → φ_hom c₁ = φ_hom c₂ := by
    intro c₁ c₂ h
    apply Spec.map_injective
    rw [hφ_spec, hφ_spec, hsecU_eq h]
  have hσ_O_dia : ∀ (a : A_O) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
      (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
      (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
      σ_O a ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ =
        σ_O a ⟨mkAdelicCusp 𝔫 g, hg⟩ := by
    rintro ⟨_, f, rfl⟩ 𝔞 g hg hg'
    exact congrArg (fun h : Γ(Y_O, U) ⟶ CommRingCat.of O ↦ h.hom f) (hφ_eq (hsec_dia 𝔞 g hg hg'))
  have hsec_factor : ∀ c : CuspPUnramFin p 𝔫,
      Spec.map (CommRingCat.ofHom ((Pi.evalRingHom (fun _ : CuspPUnramFin p 𝔫 ↦ O) c).comp
        σ_O.toRingHom)) ≫ iBdry_O = sec c := by
    intro c
    dsimp only [iBdry_O]
    rw [← Category.assoc, ← Spec.map_comp,
      show q_hom ≫ CommRingCat.ofHom ((Pi.evalRingHom _ c).comp σ_O.toRingHom) = φ_hom c from by
        apply CommRingCat.hom_ext; ext f; rfl,
      hφ_spec c, Category.assoc, hU.isoSpec_hom_fromSpec, hsecU_fac c]
  have hrange : Set.range iBdry_O.base = ⋃ c : CuspPUnramFin p 𝔫, Set.range (sec c).base := by
    apply Set.Subset.antisymm
    · rintro y ⟨x, rfl⟩
      let : Algebra A_O (CuspPUnramFin p 𝔫 → O) := σ_O.toRingHom.toAlgebra
      have : IsScalarTower O A_O (CuspPUnramFin p 𝔫 → O) :=
        IsScalarTower.of_algebraMap_eq fun o ↦ (σ_O.commutes o).symm
      have hfinA : Module.Finite A_O (CuspPUnramFin p 𝔫 → O) :=
        Module.Finite.of_restrictScalars_finite O A_O _
      have hintA : Algebra.IsIntegral A_O (CuspPUnramFin p 𝔫 → O) :=
        @Algebra.IsIntegral.of_finite A_O (CuspPUnramFin p 𝔫 → O) _ _ _ hfinA
      have hint : σ_O.toRingHom.IsIntegral := fun z ↦ hintA.isIntegral z
      obtain ⟨q, hq⟩ := hint.comap_surjective Subtype.val_injective x
      obtain ⟨c, p₀, hp₀⟩ := exists_comap_evalRingHom_eq_of_finite q
      refine Set.mem_iUnion.mpr ⟨c, p₀, ?_⟩
      rw [← hsec_factor c, Scheme.Hom.comp_apply]
      apply congrArg iBdry_O.base
      change PrimeSpectrum.comap ((Pi.evalRingHom _ c).comp σ_O.toRingHom) p₀ = x
      rw [PrimeSpectrum.comap_comp_apply, hp₀, hq]
    · refine Set.iUnion_subset fun c ↦ ?_
      rw [← hsec_factor c, Scheme.Hom.comp_base, TopCat.coe_comp]
      exact Set.range_comp_subset_range _ _
  exact
    { A_O := A_O
      iBdry_O := iBdry_O
      hiBdry_O := hiBdry_O
      σ_O := σ_O
      hσ_O_inj := Subtype.val_injective
      hσ_O_dia := hσ_O_dia
      hsec_factor := hsec_factor
      hrange_iBdry_O := hrange }

end ClosedBoundaryBuilder

end Lib.HilbertModularForms.Silliman.ConstTerm
