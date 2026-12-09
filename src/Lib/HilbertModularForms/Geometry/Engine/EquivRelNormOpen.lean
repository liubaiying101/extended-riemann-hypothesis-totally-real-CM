module

public import Lib.HilbertModularForms.Geometry.Engine.EquivRelStableOpen
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.EquationalCriterion
import TauCeti.CategoryTheory.EquivalenceRelation
import TauCeti.RingTheory.Norm.Projective

/-!
# Prime Avoidance and Norm-Cut Stable Affine Opens

Provides prime avoidance for finite subsets of affine schemes inside open subsets and constructs
an `R`-stable principal basic open inside `X.basicOpen f ≤ relInterior p₁ p₂ W` using TauCeti's
finite-projective algebra norm `Algebra.projectiveNorm` and `Algebra.projectiveNorm_mem_iff`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace Lib.HilbertModularForms.Geometry.Engine

universe u

/-- Prime avoidance on `Spec A`: a finite set of primes contained in an open `V` is separated from
`Vᶜ` by a single basic open `D(f) ⊆ V`. -/
theorem exists_basicOpen_containing_finset_le {A : Type u} [CommRing A]
    (S : Finset (PrimeSpectrum A)) {V : Set (PrimeSpectrum A)} (hV : IsOpen V)
    (hSV : (S : Set (PrimeSpectrum A)) ⊆ V) :
    ∃ f : A, (∀ p ∈ S, p ∈ PrimeSpectrum.basicOpen f) ∧
      (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) ⊆ V := by
  classical
  let I : Ideal A := PrimeSpectrum.vanishingIdeal Vᶜ
  have hI_zero : PrimeSpectrum.zeroLocus (I : Set A) = Vᶜ := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
    exact hV.isClosed_compl.closure_eq
  have hnot : ¬ (I : Set A) ⊆ ⋃ P ∈ (S.image PrimeSpectrum.asIdeal : Set (Ideal A)), (P : Set A) := by
    rw [Ideal.subset_union_prime_finite (S.image PrimeSpectrum.asIdeal).finite_toSet ⊤ ⊤]
    · rintro ⟨P, hP, hIP⟩
      rw [Finset.mem_coe, Finset.mem_image] at hP
      obtain ⟨p, hpS, rfl⟩ := hP
      have hpVc : p ∈ Vᶜ := hI_zero ▸ hIP
      exact hpVc (hSV hpS)
    · intro P hP _ _
      rw [Finset.mem_coe, Finset.mem_image] at hP
      obtain ⟨p, _, rfl⟩ := hP
      exact p.isPrime
  obtain ⟨f, hfI, hfS⟩ := Set.not_subset.mp hnot
  refine ⟨f, fun p hpS ↦ ?_, fun q hqf ↦ ?_⟩
  · change f ∉ p.asIdeal
    intro hfp
    exact hfS (Set.mem_iUnion₂.mpr ⟨p.asIdeal, Finset.mem_image_of_mem _ hpS, hfp⟩)
  · by_contra hqV
    have hqZ : q ∈ PrimeSpectrum.zeroLocus (I : Set A) := hI_zero.symm ▸ hqV
    exact hqf (hqZ hfI)

/-- For a finite locally free equivalence relation `p₁ p₂ : R ⇉ X`, an affine open `W`, and a
function `f ∈ Γ(X, W)` with `U₀ := X.basicOpen f ≤ relInterior p₁ p₂ W`, taking the finite
projective norm `N := Algebra.projectiveNorm Γ(X, U₀) (p₂^* f)` cuts out an `R`-stable affine open
`X.basicOpen N ≤ U₀` containing every point whose orbit lies in `U₀`. -/
theorem exists_relStable_affineOpen_of_basicOpen_le_relInterior {R X : Scheme.{u}}
    {p₁ p₂ : R ⟶ X} [IsEquivalenceRelation p₁ p₂] [IsFinite p₁] [Flat p₁]
    [LocallyOfFinitePresentation p₁] {W : X.Opens} (hW : IsAffineOpen W) (f : Γ(X, W))
    (hf : X.basicOpen f ≤ relInterior p₁ p₂ W) :
    ∃ U : RelStableAffineOpens p₁ p₂,
      U.val ≤ X.basicOpen f ∧
      ∀ x : X, x ∈ X.basicOpen f → (∀ z : R, p₁ z = x → p₂ z ∈ X.basicOpen f) → x ∈ U.val := by
  let hEq : IsEquivalenceRelation p₁ p₂ := inferInstance
  let U₀ : X.Opens := X.basicOpen f
  have hU₀ : IsAffineOpen U₀ := hW.basicOpen f
  have hR₀ : IsAffineOpen (p₁ ⁻¹ᵁ U₀) := hU₀.preimage p₁
  have hle : p₁ ⁻¹ᵁ U₀ ≤ p₂ ⁻¹ᵁ W := by
    intro z hz
    have hzW : p₁ z ∈ relInterior p₁ p₂ W := hf hz
    by_contra hp₂
    have hp₁ : p₁ (hEq.symm z) ∉ (W : Set X) := by
      simpa [← Scheme.Hom.comp_apply, hEq.symmetry₁] using hp₂
    exact hzW ⟨hEq.symm z, hp₁, by simp [← Scheme.Hom.comp_apply, hEq.symmetry₂]⟩
  let _ : Algebra Γ(X, U₀) Γ(R, p₁ ⁻¹ᵁ U₀) := (p₁.app U₀).hom.toAlgebra
  have hfin : (p₁.app U₀).hom.Finite := p₁.finite_app U₀ hU₀
  have hflat : (p₁.app U₀).hom.Flat := by
    rw [Scheme.Hom.app_eq_appLE]; exact p₁.flat_appLE hU₀ hR₀ le_rfl
  have hfp : (p₁.app U₀).hom.FinitePresentation := by
    rw [Scheme.Hom.app_eq_appLE]; exact p₁.finitePresentation_appLE hU₀ hR₀ le_rfl
  have : Module.Finite Γ(X, U₀) Γ(R, p₁ ⁻¹ᵁ U₀) := RingHom.finite_algebraMap.mp hfin
  have : Module.Flat Γ(X, U₀) Γ(R, p₁ ⁻¹ᵁ U₀) := RingHom.flat_algebraMap_iff.mp hflat
  have : Algebra.FinitePresentation Γ(X, U₀) Γ(R, p₁ ⁻¹ᵁ U₀) :=
    RingHom.finitePresentation_algebraMap.mpr hfp
  have : Module.FinitePresentation Γ(X, U₀) Γ(R, p₁ ⁻¹ᵁ U₀) :=
    Module.FinitePresentation.of_finite_of_finitePresentation Γ(X, U₀) Γ(R, p₁ ⁻¹ᵁ U₀)
  have : Module.Projective Γ(X, U₀) Γ(R, p₁ ⁻¹ᵁ U₀) :=
    Module.Flat.projective_of_finitePresentation
  let g : Γ(R, p₁ ⁻¹ᵁ U₀) := p₂.appLE W (p₁ ⁻¹ᵁ U₀) hle f
  let N : Γ(X, U₀) := Algebra.projectiveNorm Γ(X, U₀) g
  have hxN (x : X) :
      x ∈ X.basicOpen N ↔ x ∈ U₀ ∧ ∀ z : R, p₁ z = x → p₂ z ∈ U₀ := by
    refine ⟨fun hx ↦ ⟨X.basicOpen_le N hx, ?_⟩, fun ⟨hxU₀, hxorb⟩ ↦ ?_⟩
    · have hxU₀ : x ∈ U₀ := X.basicOpen_le N hx
      rw [hU₀.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hxU₀⟩ N,
        Algebra.projectiveNorm_mem_iff] at hx
      intro z hzx
      have hzR₀ : z ∈ p₁ ⁻¹ᵁ U₀ := by simpa [hzx] using hxU₀
      let P : Ideal Γ(R, p₁ ⁻¹ᵁ U₀) := (hR₀.primeIdealOf ⟨z, hzR₀⟩).asIdeal
      have hP_over : P.LiesOver (hU₀.primeIdealOf ⟨x, hxU₀⟩).asIdeal := by
        refine ⟨?_⟩
        have hcom := IsAffineOpen.comap_primeIdealOf_appLE U₀ hU₀ (p₁ ⁻¹ᵁ U₀) hR₀ le_rfl hzR₀
        rw [← Scheme.Hom.app_eq_appLE] at hcom
        have hcom' := congrArg PrimeSpectrum.asIdeal hcom
        change (hU₀.primeIdealOf ⟨x, hxU₀⟩).asIdeal =
          P.comap (algebraMap Γ(X, U₀) Γ(R, p₁ ⁻¹ᵁ U₀))
        rw [RingHom.algebraMap_toAlgebra]
        simpa [P, hzx] using hcom'.symm
      have hgP : g ∉ P := fun hg ↦ hx ⟨P, ⟨(hR₀.primeIdealOf ⟨z, hzR₀⟩).isPrime, hP_over⟩, hg⟩
      have hzbg : z ∈ R.basicOpen g :=
        (hR₀.mem_basicOpen_iff_notMem_primeIdealOf ⟨z, hzR₀⟩ g).mpr hgP
      rw [Scheme.basicOpen_appLE] at hzbg
      exact hzbg.2
    · rw [hU₀.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hxU₀⟩ N,
        Algebra.projectiveNorm_mem_iff]
      rintro ⟨P, ⟨hP, hPover⟩, hgP⟩
      let q : Spec Γ(R, p₁ ⁻¹ᵁ U₀) := ⟨P, hP⟩
      let z : R := hR₀.fromSpec q
      have hzR₀ : z ∈ p₁ ⁻¹ᵁ U₀ := by
        change z ∈ (p₁ ⁻¹ᵁ U₀ : Set R)
        rw [← hR₀.range_fromSpec]
        exact ⟨q, rfl⟩
      have hzx : p₁ z = x := by
        have hcomp : p₁ z = hU₀.fromSpec (Spec.map (p₁.appLE U₀ (p₁ ⁻¹ᵁ U₀) le_rfl) q) :=
          (Scheme.Hom.comp_apply hR₀.fromSpec p₁ q).symm.trans <|
            (congrArg (fun k : Spec Γ(R, p₁ ⁻¹ᵁ U₀) ⟶ X ↦ k q)
              (hU₀.SpecMap_appLE_fromSpec p₁ hR₀ le_rfl).symm).trans
              (Scheme.Hom.comp_apply (Spec.map (p₁.appLE U₀ (p₁ ⁻¹ᵁ U₀) le_rfl)) hU₀.fromSpec q)
        rw [hcomp]
        have hspec : Spec.map (p₁.appLE U₀ (p₁ ⁻¹ᵁ U₀) le_rfl) q =
            hU₀.primeIdealOf ⟨x, hxU₀⟩ := by
          apply PrimeSpectrum.ext
          have hover := (Ideal.over_def P (hU₀.primeIdealOf ⟨x, hxU₀⟩).asIdeal).symm
          rw [Ideal.under, RingHom.algebraMap_toAlgebra, Scheme.Hom.app_eq_appLE] at hover
          exact (congrArg PrimeSpectrum.asIdeal (Spec.map_apply _ q)).trans hover
        rw [hspec, hU₀.fromSpec_primeIdealOf]
      have hzbg : z ∈ R.basicOpen g := by
        rw [Scheme.basicOpen_appLE]
        exact ⟨hzR₀, hxorb z hzx⟩
      have hPbg : q ∈ PrimeSpectrum.basicOpen g := by
        rw [← hR₀.fromSpec_preimage_basicOpen]
        exact hzbg
      exact hPbg hgP
  have hfwd : ∀ z : R, p₁ z ∈ X.basicOpen N → p₂ z ∈ X.basicOpen N := by
    intro z hz
    obtain ⟨_, h1⟩ := (hxN (p₁ z)).mp hz
    refine (hxN (p₂ z)).mpr ⟨h1 z rfl, fun w hwp ↦ ?_⟩
    obtain ⟨t, htz, htw⟩ := Scheme.Pullback.exists_preimage_pullback z w hwp.symm
    have hpu₁ : p₁ (hEq.trans t) = p₁ z := by
      simp [← Scheme.Hom.comp_apply, htz]
    have hpu₂ : p₂ (hEq.trans t) = p₂ w := by
      simp [← Scheme.Hom.comp_apply, htw]
    exact hpu₂ ▸ h1 (hEq.trans t) hpu₁
  have hstab : IsRelStable p₁ p₂ (X.basicOpen N) := by
    apply Opens.ext
    ext z
    change p₁ z ∈ X.basicOpen N ↔ p₂ z ∈ X.basicOpen N
    refine ⟨hfwd z, fun hz ↦ ?_⟩
    have hz' : p₁ (hEq.symm z) ∈ X.basicOpen N := by
      simpa [← Scheme.Hom.comp_apply, hEq.symmetry₁] using hz
    simpa [← Scheme.Hom.comp_apply, hEq.symmetry₂] using hfwd (hEq.symm z) hz'
  exact ⟨⟨X.basicOpen N, hU₀.basicOpen N, hstab⟩, X.basicOpen_le N,
    fun x hx hxorb ↦ (hxN x).mpr ⟨hx, hxorb⟩⟩

end Lib.HilbertModularForms.Geometry.Engine
