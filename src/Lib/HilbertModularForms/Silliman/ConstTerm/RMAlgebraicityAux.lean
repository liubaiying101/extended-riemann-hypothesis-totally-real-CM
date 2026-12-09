module

public import Lib.HilbertModularForms.Geometry.RMModuli.RMThetaLattice
public import Lib.Shimura.ThetaGroup
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Lib.Shimura.AbelianScheme.IsogenyFlatness
import Lib.Shimura.AbelianScheme.Pairings
import Lib.Shimura.ArcExtension
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.MvPolynomial
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.Algebra.Star.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.Cokernel
import TauCeti.AlgebraicGeometry.GroupScheme.Etale
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic

/-!
# Auxiliary Algebraicity, Appell–Humbert `Pic` Uniqueness, and Finite-Étale Kernel Comparison

Three engines for `RMDiamondAlgebraicity.lean`:
1. `isAlgebraic_of_finite_aut_orbit`: over any subfield `K ⊆ ℂ`, a complex number with finite
   `Aut_K(ℂ)`-orbit is algebraic over `K`.
2. `picClass_eq_of_hasThetaCoords_eq_riemannForm_and_char`: Appell–Humbert `Pic` uniqueness on a
   uniformized complex abelian variety via `exists_section_of_hasThetaCoords`.
3. `exists_iso_of_same_kernel_points`: two complex abelian-variety isogenies `f₁ : A ⟶ B₁` and
   `f₂ : A ⟶ B₂` sharing `f_i ≫ f_i_dual = M • 𝟙 A` (`M ≠ 0`) and the same `ℂ`-point kernel differ
   by a unique additive isomorphism `ψ : B₁ ≅ B₂`, via finite-étale splitting over `ℂ` and
   `TauCeti.GroupScheme.isColimitKernelCofork`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over
open Lib.HilbertModularForms
  Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle New.ThetaTori New.Variety

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section FieldOrbitAlgebraicity

/-- If `α : ℂ` has a finite orbit under `ℂ ≃ₐ[K] ℂ` for a subfield `K ⊆ ℂ`, then `α` is algebraic
over `K`. -/
theorem isAlgebraic_of_finite_aut_orbit (K : Subfield ℂ) (α : ℂ)
    (hfin : Set.Finite (Set.range fun σ : ℂ ≃ₐ[K] ℂ ↦ σ α)) :
    IsAlgebraic K α := by
  classical
  by_contra htr
  have hind : AlgebraicIndependent K ((↑) : ({α} : Set ℂ) → ℂ) := by
    refine algebraicIndependent_iff.mpr fun p hp ↦ ?_
    let toPoly : MvPolynomial ({α} : Set ℂ) K →ₐ[K] Polynomial K :=
      MvPolynomial.aeval fun _ ↦ Polynomial.X
    let fromPoly : Polynomial K →ₐ[K] MvPolynomial ({α} : Set ℂ) K :=
      Polynomial.aeval (MvPolynomial.X ⟨α, Set.mem_singleton α⟩)
    have hleft : fromPoly.comp toPoly = AlgHom.id K _ := by
      ext ⟨x, hx⟩
      have hx' : (⟨x, hx⟩ : ({α} : Set ℂ)) = ⟨α, Set.mem_singleton α⟩ :=
        Subtype.ext (Set.mem_singleton_iff.mp hx)
      simp [toPoly, fromPoly, hx']
    have hcomp : (Polynomial.aeval α).comp toPoly =
        MvPolynomial.aeval ((↑) : ({α} : Set ℂ) → ℂ) := by
      ext ⟨x, hx⟩
      simp [toPoly, Set.mem_singleton_iff.mp hx]
    have h_aeval : Polynomial.aeval α (toPoly p) = 0 := by
      have h1 := AlgHom.congr_fun hcomp p
      simpa [hp] using h1
    have hp0 : toPoly p = 0 := by
      by_contra hne; exact htr ⟨toPoly p, hne, h_aeval⟩
    have h2 := AlgHom.congr_fun hleft p
    simpa [hp0] using h2.symm
  obtain ⟨t, hαt, ht⟩ := exists_isTranscendenceBasis_superset hind
  have hα_mem : α ∈ t := hαt (Set.mem_singleton α)
  let A_sub : Subalgebra K ℂ := Algebra.adjoin K (Set.range ((↑) : t → ℂ))
  let e_poly : MvPolynomial t K ≃ₐ[K] A_sub := ht.1.aevalEquiv
  let L : IntermediateField K ℂ := IntermediateField.adjoin K (Set.range ((↑) : t → ℂ))
  have hA_le_L : A_sub ≤ L.toSubalgebra := by
    rw [Algebra.adjoin_le_iff]; exact IntermediateField.subset_adjoin K _
  let iAL : A_sub →+* L := (Subalgebra.inclusion hA_le_L).toRingHom
  let _ : Algebra A_sub L := iAL.toAlgebra
  have h_algMap_val (a : A_sub) : ((algebraMap A_sub L a : L) : ℂ) = (a : ℂ) := rfl
  have hfrac : IsFractionRing A_sub L := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      exact ((map_ne_zero_iff iAL (Subalgebra.inclusion_injective hA_le_L)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp x.2)).isUnit
    · intro z
      let liftHom : FractionRing A_sub →+* ℂ :=
        IsLocalization.lift (M := nonZeroDivisors A_sub) (g := A_sub.val.toRingHom) fun y ↦ by
          have hy : (y : A_sub) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
          exact (show ((y : A_sub) : ℂ) ≠ 0 from fun h0 ↦ hy (Subtype.ext h0)).isUnit
      let F_img : IntermediateField K ℂ :=
        { liftHom.fieldRange with
          algebraMap_mem' := fun c ↦
            ⟨algebraMap A_sub (FractionRing A_sub) ⟨algebraMap K ℂ c, A_sub.algebraMap_mem c⟩,
              by simp [liftHom]⟩ }
      have hz_mem : (z : ℂ) ∈ liftHom.fieldRange := by
        have hle : L ≤ F_img := by
          rw [IntermediateField.adjoin_le_iff]
          rintro _ ⟨y, rfl⟩
          exact ⟨algebraMap A_sub (FractionRing A_sub)
            ⟨y.1, Algebra.subset_adjoin (Set.mem_range_self y)⟩, by simp [liftHom]⟩
        exact hle z.2
      obtain ⟨q, hq⟩ := hz_mem
      obtain ⟨⟨a', ⟨b', hb'⟩⟩, hq'⟩ := IsLocalization.surj (nonZeroDivisors A_sub) q
      refine ⟨(a', ⟨b', hb'⟩), ?_⟩
      apply Subtype.ext
      have h1 := congrArg liftHom hq'
      simp only [map_mul, liftHom, IsLocalization.lift_eq, Subalgebra.coe_val,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
      change (z : ℂ) * (b' : ℂ) = (a' : ℂ)
      rw [← hq]; exact h1
    · intro x y hxy
      exact ⟨1, by simpa using Subalgebra.inclusion_injective hA_le_L hxy⟩
  have hL_alg : Algebra.IsAlgebraic L ℂ := ht.isAlgebraic_field
  have : IsAlgClosure L ℂ := ⟨inferInstance, hL_alg⟩
  have hshift (n : ℕ) : ∃ σ : ℂ ≃ₐ[K] ℂ, σ α = α + (n : ℂ) := by
    let fwd : MvPolynomial t K →ₐ[K] MvPolynomial t K :=
      MvPolynomial.aeval fun x : t ↦ if x.1 = α then MvPolynomial.X x + MvPolynomial.C (n : K)
        else MvPolynomial.X x
    let bwd : MvPolynomial t K →ₐ[K] MvPolynomial t K :=
      MvPolynomial.aeval fun x : t ↦ if x.1 = α then MvPolynomial.X x - MvPolynomial.C (n : K)
        else MvPolynomial.X x
    have hfb : fwd.comp bwd = AlgHom.id K _ := by
      ext x; by_cases hx : x.1 = α <;> simp [fwd, bwd, hx]
    have hbf : bwd.comp fwd = AlgHom.id K _ := by
      ext x; by_cases hx : x.1 = α <;> simp [fwd, bwd, hx]
    let e_mv : MvPolynomial t K ≃ₐ[K] MvPolynomial t K := AlgEquiv.ofAlgHom fwd bwd hfb hbf
    let e_A : A_sub ≃ₐ[K] A_sub := (e_poly.symm.trans e_mv).trans e_poly
    let e_L_ring : L ≃+* L :=
      IsLocalization.ringEquivOfRingEquiv (M := nonZeroDivisors A_sub)
        (T := nonZeroDivisors A_sub) L L e_A.toRingEquiv (by
          ext y
          simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
          exact ⟨fun ⟨a, ha, hay⟩ ↦ by
              subst hay; exact (map_ne_zero_iff e_A.toRingEquiv e_A.injective).mpr ha,
            fun hy ↦ ⟨e_A.symm y,
              (map_ne_zero_iff e_A.symm.toRingEquiv e_A.symm.injective).mpr hy,
              e_A.apply_symm_apply y⟩⟩)
    let σ_ring : ℂ ≃+* ℂ := IsAlgClosure.equivOfEquiv ℂ ℂ e_L_ring
    have hσ_L (z : L) : σ_ring (z : ℂ) = (e_L_ring z : ℂ) :=
      IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ e_L_ring z
    have hσ_A (a : A_sub) : σ_ring (a : ℂ) = (e_A a : ℂ) := by
      have h1 := hσ_L (algebraMap A_sub L a)
      have h2 : e_L_ring (algebraMap A_sub L a) = algebraMap A_sub L (e_A a) :=
        IsLocalization.ringEquivOfRingEquiv_eq _ a
      simpa [h_algMap_val, h2] using h1
    let σ : ℂ ≃ₐ[K] ℂ :=
      { σ_ring with
        commutes' := fun c ↦ by
          have hc := hσ_A (algebraMap K A_sub c)
          simpa [AlgEquiv.commutes] using hc }
    refine ⟨σ, ?_⟩
    let α_elem : A_sub := ⟨α, Algebra.subset_adjoin ⟨⟨α, hα_mem⟩, rfl⟩⟩
    have hαA : α_elem = e_poly (MvPolynomial.X ⟨α, hα_mem⟩) := by
      apply Subtype.ext
      change α = MvPolynomial.aeval ((↑) : t → ℂ) (MvPolynomial.X ⟨α, hα_mem⟩)
      simp
    have h1 := hσ_A α_elem
    have h2 : (e_A α_elem : ℂ) = α + (n : ℂ) := by
      rw [hαA]
      have heX : (e_poly (MvPolynomial.X ⟨α, hα_mem⟩) : ℂ) = α := congrArg Subtype.val hαA.symm
      simp [e_A, e_mv, fwd, heX]
    simpa [σ, α_elem, h2] using h1
  choose σ hσ using hshift
  have hsub : Set.range (fun n : ℕ ↦ α + (n : ℂ)) ⊆ Set.range (fun τ : ℂ ≃ₐ[K] ℂ ↦ τ α) := by
    rintro _ ⟨n, rfl⟩; exact ⟨σ n, hσ n⟩
  have hinf : (Set.range (fun n : ℕ ↦ α + (n : ℂ))).Infinite :=
    Set.infinite_range_of_injective fun m n hmn ↦ Nat.cast_injective (add_left_cancel hmn)
  exact hinf (hfin.subset hsub)

end FieldOrbitAlgebraicity

section AppellHumbertUniqueness

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
/-- Appell–Humbert `Pic` uniqueness on a uniformized complex abelian variety: if two projective
embeddings `N₁, N₂` with `ParallelogramLaw` have theta coordinates with the same Riemann form and
same multiplier on `u.lattice`, and dual-lattice translations lift to `N₁`, then
`N₁.picClass = N₂.picClass`. -/
theorem picClass_eq_of_hasThetaCoords_eq_riemannForm_and_char
    {A : Over (Spec (.of ℂ))} [IsAbelianScheme A]
    (u : Uniformisation A (RMComplexSpace F))
    {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂]
    {N₁ : LineBundle A.left ι₁} {N₂ : LineBundle A.left ι₂}
    (hN₂ : N₂.IsProjEmbedding A.hom)
    (hPar₁ : N₁.picClass.ParallelogramLaw) (hPar₂ : N₂.picClass.ParallelogramLaw)
    {B₁ B₂ : ThetaTori.LatticeForm u.lattice} [IsPosRiemann B₁]
    {χ₁ χ₂ : RMComplexSpace F → ℂ} {θ₁ : RMComplexSpace F → ι₁ → ℂ} {θ₂ : RMComplexSpace F → ι₂ → ℂ}
    (h₁ : HasThetaCoords u.lattice (atGeneric u.expMap) N₁ B₁ χ₁ θ₁)
    (h₂ : HasThetaCoords u.lattice (atGeneric u.expMap) N₂ B₂ χ₂ θ₂)
    (h_riem : B₁.riemannForm = B₂.riemannForm)
    (h_char : ∀ l ∈ u.lattice, χ₁ l = χ₂ l)
    {n_tors : ℕ} (hn_tors : n_tors ≠ 0)
    (h_tors_lift : ∀ a ∈ B₁.dualLattice,
      n_tors • a ∈ u.lattice ∧ ∃ Φ : Module.End ℂ (N₁.H0 ℂ), IsTranslationLift N₁ (u.expMap a) Φ) :
    N₁.picClass = N₂.picClass := by
  obtain ⟨θ₂', h₂'⟩ : ∃ θ₂', HasThetaCoords u.lattice (atGeneric u.expMap) N₂ B₁ χ₁ θ₂' :=
    ⟨_, h₂.isLinearSystem, h₁.isAppellHumbert,
      fun j ↦ h₂.isAppellHumbert.exp_mul_mem_thetaSpace h₁.isAppellHumbert h_riem.symm
        (fun l hl ↦ (h_char l hl).symm) (h₂.mem_thetaSpace j),
      fun w ↦ (h₂.hasFieldCoords w).smul (by simp)⟩
  have h_cls :
      (((N₁.pull (𝟙 A : A ⟶ A).left).pull (n_tors • 𝟙 A).left).mul (N₂.pow (n_tors ^ 2))).picClass =
        ((N₂.pull (n_tors • 𝟙 A).left).mul ((N₁.pull (𝟙 A : A ⟶ A).left).pow (n_tors ^ 2))).picClass := by
    simp only [Over.id_left, LineBundle.pull_id, LineBundle.picClass_mul, picClass_pow,
      ← Pic.pull_picClass, pull_nsmul_eq_sq_smul hPar₁ n_tors, pull_nsmul_eq_sq_smul hPar₂ n_tors]
    abel
  obtain ⟨e, -, he_cls, he_id⟩ :=
    exists_section_of_hasThetaCoords u h₁ (fun l hl ↦ (u.eq_zero_iff l).1 hl)
      (Nat.cast_ne_zero.mpr hn_tors).isUnit h_tors_lift hN₂ (𝟙 A) rfl (fun z ↦ by simp) h₂' rfl
      h_cls
  have he1 : e = 𝟙 A := by simpa using he_id
  simpa [he1] using he_cls.symm

end AppellHumbertUniqueness

section FiniteEtaleKernelComparison

/-- Over `Spec ℂ`, a finite étale scheme `K` is the disjoint union of its `ℂ`-points:
`∐_{p : K(ℂ)} Spec ℂ ≅ K`. -/
theorem isIso_sigmaDesc_points_of_isFinite_etale_complex
    (K : Over (Spec (.of ℂ))) [IsFinite K.hom] [Etale K.hom] :
    IsIso (Sigma.desc fun p : 𝟙_ (Over (Spec (.of ℂ))) ⟶ K ↦ p.left) := by
  let s (p : 𝟙_ (Over (Spec (.of ℂ))) ⟶ K) : Spec (.of ℂ) ⟶ K.left := p.left
  have hsec (p) : s p ≫ K.hom = 𝟙 _ := Over.w p
  have h_open (p) : IsOpenImmersion (s p) := by
    have : IsSplitMono (s p) := ⟨⟨⟨K.hom, hsec p⟩⟩⟩
    have : Etale (s p ≫ K.hom) := by rw [hsec]; infer_instance
    have : Etale (s p) := Etale.of_comp _ K.hom
    exact IsOpenImmersion.of_etale_of_universallyInjective _
  have hdisj (p q) (hpq : p ≠ q) : Disjoint (Set.range (s p)) (Set.range (s q)) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨t, rfl⟩ ⟨u, hu⟩
    have hr : Set.range (s p) ⊆ Set.range (s q) := by
      rintro _ ⟨t', rfl⟩; exact ⟨u, hu.trans (congrArg (s p) (Subsingleton.elim t t'))⟩
    let l := IsOpenImmersion.lift (s q) (s p) hr
    have hls : l ≫ s q = s p := IsOpenImmersion.lift_fac _ _ _
    have hl : l = 𝟙 _ := by
      rw [← Category.comp_id l, ← hsec q, ← Category.assoc, hls, hsec, hsec]
    exact hpq (OverMorphism.ext (by simpa [hl] using hls.symm))
  have : IsAffine K.left := isAffine_of_isAffineHom K.hom
  let : Algebra ℂ Γ(K.left, ⊤) := ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ K.hom.appTop).hom.toAlgebra
  have hf : algebraMap ℂ Γ(K.left, ⊤) = ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ K.hom.appTop).hom := rfl
  have : Module.Finite ℂ Γ(K.left, ⊤) := K.hom.moduleFinite_appTop hf
  have : IsArtinianRing Γ(K.left, ⊤) := isArtinian_of_tower ℂ inferInstance
  have : Finite K.left := Finite.of_equiv _ K.left.isoSpec.hom.homeomorph.symm.toEquiv
  let s0 : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  let ev (p : 𝟙_ (Over (Spec (.of ℂ))) ⟶ K) : K.left := s p s0
  have hev_inj : Function.Injective ev := fun p q hpq ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj p q hne) ⟨s0, rfl⟩ ⟨s0, hpq.symm⟩
  have hcard : Nat.card (𝟙_ (Over (Spec (.of ℂ))) ⟶ K) = Nat.card K.left :=
    (K.hom.natCard_eq_finrank_of_etale s0).trans (K.hom.natCard_source_eq_finrank_of_etale s0).symm
  have : Finite (𝟙_ (Over (Spec (.of ℂ))) ⟶ K) := Finite.of_injective ev hev_inj
  let : Fintype (𝟙_ (Over (Spec (.of ℂ))) ⟶ K) := Fintype.ofFinite _
  let : Fintype K.left := Fintype.ofFinite _
  have hev_surj : Function.Surjective ev :=
    ((Fintype.bijective_iff_injective_and_card ev).mpr
      ⟨hev_inj, by simpa [Nat.card_eq_fintype_card] using hcard⟩).2
  refine (isIso_iff_isOpenImmersion_and_surjective (Sigma.desc s)).2
    ⟨isOpenImmersion_sigmaDesc _ _ hdisj, ⟨fun z ↦ ?_⟩⟩
  obtain ⟨p, rfl⟩ := hev_surj z
  refine ⟨Sigma.ι (fun _ ↦ Spec (.of ℂ)) p s0, ?_⟩
  rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]

/-- Package an `AddObj` over `S` as a `Grp (Over S)`. -/
def addObjToGrp {S : Scheme.{0}} (A : Over S) [AddObj A] : Grp (Over S) :=
  { X := A
    grp :=
      { one := AddMonObj.zero (X := A)
        mul := AddMonObj.add (X := A)
        inv := AddGrpObj.neg (X := A)
        one_mul := AddMonObj.zero_add (X := A)
        mul_one := AddMonObj.add_zero (X := A)
        mul_assoc := AddMonObj.add_assoc (X := A)
        left_inv := AddGrpObj.left_neg (X := A)
        right_inv := AddGrpObj.right_neg (X := A) } }

/-- Package an additive morphism `f : A ⟶ B` as a `Grp (Over S)` morphism. -/
def isAdditiveToGrpHom {S : Scheme.{0}} {A B : Over S} [AddObj A] [AddObj B]
    (f : A ⟶ B) [IsAdditive f] : addObjToGrp A ⟶ addObjToGrp B :=
  { hom :=
      { hom := f
        isMonHom_hom := ⟨IsAddMonHom.zero_hom f, IsAddMonHom.add_hom f⟩ } }

/-- Two isogenies `f₁ : A ⟶ B₁` and `f₂ : A ⟶ B₂` between complex abelian varieties satisfying
`f_i ≫ f_i_dual = M • 𝟙 A`, `f_i_dual ≫ f_i = M • 𝟙 B_i` (`M ≠ 0`), with étale `M • 𝟙 A` and the
same `ℂ`-point kernel, differ by a unique additive isomorphism `ψ : B₁ ≅ B₂` with
`f₁ ≫ ψ.hom = f₂`. -/
theorem exists_iso_of_same_kernel_points
    {A B₁ B₂ : Over (Spec (.of ℂ))} [IsAbelianScheme A] [IsAbelianScheme B₁] [IsAbelianScheme B₂]
    (f₁ : A ⟶ B₁) (f₁_dual : B₁ ⟶ A) (f₂ : A ⟶ B₂) (f₂_dual : B₂ ⟶ A)
    [IsAdditive f₁] [IsAdditive f₂] {M : ℕ} (hM : M ≠ 0)
    (hM_et : Etale (M • 𝟙 A).left) (hM_lqf : LocallyQuasiFinite (M • 𝟙 A).left)
    (h1_l : f₁ ≫ f₁_dual = M • 𝟙 A) (h1_r : f₁_dual ≫ f₁ = M • 𝟙 B₁)
    (h2_l : f₂ ≫ f₂_dual = M • 𝟙 A) (h2_r : f₂_dual ≫ f₂ = M • 𝟙 B₂)
    (h_ker : ∀ x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A, x ≫ f₁ = 0 ↔ x ≫ f₂ = 0) :
    ∃ ψ : B₁ ≅ B₂, IsAdditive ψ.hom ∧ f₁ ≫ ψ.hom = f₂ := by
  have mk_isog : ∀ {B : Over (Spec (.of ℂ))} [IsAbelianScheme B] (f : A ⟶ B) (fd : B ⟶ A)
      [IsAdditive f], f ≫ fd = M • 𝟙 A → fd ≫ f = M • 𝟙 B →
      IsIsogeny f ∧ Etale f.left := fun {B} _ f fd _ hfl hfr ↦ by
    have h_lqf : LocallyQuasiFinite f.left := by
      have : LocallyQuasiFinite (f.left ≫ fd.left) := by
        rw [← Over.comp_left, hfl]; exact hM_lqf
      exact LocallyQuasiFinite.of_comp f.left fd.left
    have h_surj : AlgebraicGeometry.Surjective f.left := by
      have h_surjM : AlgebraicGeometry.Surjective (M • 𝟙 B).left :=
        (inferInstance : IsAbelianScheme B).nsmul_surjective M hM
      rw [← hfr, Over.comp_left] at h_surjM
      exact AlgebraicGeometry.Surjective.of_comp fd.left f.left
    have h_isog : IsIsogeny f := isIsogeny_of_locallyQuasiFinite f h_lqf h_surj
    have : LocallyOfFinitePresentation (f.left ≫ B.hom) := by rw [Over.w]; infer_instance
    have : LocallyOfFinitePresentation f.left := locallyOfFinitePresentation_of_comp f.left B.hom
    have : FormallyUnramified f.left := by
      have : FormallyUnramified (f.left ≫ fd.left) := by
        rw [← Over.comp_left, hfl]; infer_instance
      exact FormallyUnramified.of_comp f.left fd.left
    exact ⟨h_isog, Etale.of_formallyUnramified_of_flat f.left⟩
  obtain ⟨h_isog1, h_et1⟩ := mk_isog f₁ f₁_dual h1_l h1_r
  obtain ⟨h_isog2, h_et2⟩ := mk_isog f₂ f₂_dual h2_l h2_r
  have : IsIsogeny f₁ := h_isog1
  have : Etale f₁.left := h_et1
  have : IsIsogeny f₂ := h_isog2
  have : Etale f₂.left := h_et2
  have factor : ∀ {H₁ H₂ : Over (Spec (.of ℂ))} [IsAbelianScheme H₁] [IsAbelianScheme H₂]
      (u : A ⟶ H₁) (v : A ⟶ H₂) [IsIsogeny u] [IsAdditive v] [Etale u.left],
      (∀ x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A, x ≫ u = 0 → x ≫ v = 0) →
      ∃ w : addObjToGrp H₁ ⟶ addObjToGrp H₂, isAdditiveToGrpHom u ≫ w = isAdditiveToGrpHom v := by
    intro H₁ H₂ _ _ u v _ _ _ huv
    let gu := isAdditiveToGrpHom u
    let gv := isAdditiveToGrpHom v
    have h_et_gu : Etale gu.hom.hom.left := by change Etale u.left; infer_instance
    have : IsFinite gu.hom.hom.left := by change IsFinite u.left; infer_instance
    have : Flat gu.hom.hom.left := by change Flat u.left; infer_instance
    have : AlgebraicGeometry.Surjective gu.hom.hom.left := by
      change AlgebraicGeometry.Surjective u.left; infer_instance
    have : QuasiCompact gu.hom.hom.left := inferInstance
    have : Etale (kernel gu).X.hom := Grp.etale_kernel_hom gu h_et_gu
    have : IsFinite (kernel gu).X.hom := TauCeti.GroupScheme.isFinite_kernel_hom gu
    have : IsIso (Sigma.desc fun p : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (kernel gu).X ↦ p.left) :=
      isIso_sigmaDesc_points_of_isFinite_etale_complex (kernel gu).X
    have hkill : kernel.ι gu ≫ gv = 0 := by
      ext1; ext1
      rw [← cancel_epi (Sigma.desc fun p : 𝟙_ (Over (Spec (.of ℂ))) ⟶ (kernel gu).X ↦ p.left)]
      apply Sigma.hom_ext
      intro p
      rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc]
      have h0_eq : ∀ {H : Over (Spec (.of ℂ))} [AddObj H],
          (0 : 𝟙_ (Over (Spec (.of ℂ))) ⟶ H) = MonObj.one (X := (addObjToGrp H).X) := fun {_} _ ↦ by
        change toUnit _ ≫ AddMonObj.zero = AddMonObj.zero
        rw [toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
      have hpu : (p ≫ (kernel.ι gu).hom.hom) ≫ u = 0 := by
        have hk := congrArg (fun k : kernel gu ⟶ addObjToGrp H₁ ↦ p ≫ k.hom.hom) (kernel.condition gu)
        have h_lhs : p ≫ (kernel.ι gu ≫ gu).hom.hom = (p ≫ (kernel.ι gu).hom.hom) ≫ u :=
          (Category.assoc p (kernel.ι gu).hom.hom u).symm
        have h_rhs : p ≫ (0 : kernel gu ⟶ addObjToGrp H₁).hom.hom =
            MonObj.one (X := (addObjToGrp H₁).X) := by
          change p ≫ (toUnit (kernel gu).X ≫ MonObj.one (X := (addObjToGrp H₁).X)) = _
          rw [← Category.assoc, toUnit_unique (p ≫ toUnit _) (𝟙 _), Category.id_comp]
        rw [h_lhs, h_rhs] at hk
        exact hk.trans h0_eq.symm
      have hpv := (huv (p ≫ (kernel.ι gu).hom.hom) hpu).trans h0_eq
      have h_rhs2 : p.left ≫ (0 : kernel gu ⟶ addObjToGrp H₂).hom.hom.left =
          (MonObj.one (X := (addObjToGrp H₂).X)).left := by
        change p.left ≫ (toUnit (kernel gu).X ≫ MonObj.one (X := (addObjToGrp H₂).X)).left = _
        rw [← Over.comp_left, ← Category.assoc, toUnit_unique (p ≫ toUnit _) (𝟙 _), Category.id_comp]
      rw [h_rhs2]
      exact (Category.assoc p.left (kernel.ι gu).hom.hom.left v.left).symm.trans
        (congrArg CommaMorphism.left hpv)
    let hc := TauCeti.GroupScheme.isColimitKernelCofork gu
    exact ⟨hc.desc (CokernelCofork.ofπ gv hkill), hc.fac (CokernelCofork.ofπ gv hkill) .one⟩
  obtain ⟨w₁₂, hw₁₂⟩ := factor f₁ f₂ fun x hx ↦ (h_ker x).mp hx
  obtain ⟨w₂₁, hw₂₁⟩ := factor f₂ f₁ fun x hx ↦ (h_ker x).mpr hx
  have : Epi f₁.left := Flat.epi_of_flat_of_surjective f₁.left
  have : Epi f₂.left := Flat.epi_of_flat_of_surjective f₂.left
  have : Epi f₁ := Over.epi_of_epi_left f₁
  have : Epi f₂ := Over.epi_of_epi_left f₂
  let j₁₂ : B₁ ⟶ B₂ := w₁₂.hom.hom
  let j₂₁ : B₂ ⟶ B₁ := w₂₁.hom.hom
  have hw₁ : f₁ ≫ j₁₂ = f₂ := congrArg (fun k ↦ k.hom.hom) hw₁₂
  have hw₂ : f₂ ≫ j₂₁ = f₁ := congrArg (fun k ↦ k.hom.hom) hw₂₁
  have h121 : j₁₂ ≫ j₂₁ = 𝟙 B₁ :=
    (cancel_epi f₁).1 (by rw [← Category.assoc, hw₁, hw₂, Category.comp_id])
  have h212 : j₂₁ ≫ j₁₂ = 𝟙 B₂ :=
    (cancel_epi f₂).1 (by rw [← Category.assoc, hw₂, hw₁, Category.comp_id])
  exact ⟨{ hom := j₁₂, inv := j₂₁, hom_inv_id := h121, inv_hom_id := h212 },
    ⟨w₁₂.hom.isMonHom_hom.one_hom, w₁₂.hom.isMonHom_hom.mul_hom⟩, hw₁⟩

end FiniteEtaleKernelComparison

end Lib.HilbertModularForms.Silliman.ConstTerm
