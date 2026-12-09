module

public import Lib.AlgebraicGeometry.Degeneration.FourierAlgebraicLaurentBase
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.RingTheory.Affinoid.Subdomain.Laurent
import Lib.AlgebraicGeometry.Degeneration.FourierAlgebraicRegular
public import Lib.AlgebraicGeometry.Degeneration.PolyannulusAffinoid
import Lib.General.Geometry.LineBundles
import Mathlib.Tactic.Lemma

/-!
# Overlap Algebras and Scheme-Reduction Lemmas for Toric Covers

Defines `LaurentAway₂`, the 2-chart overlap Laurent fraction algebra of `Polyannulus (DVRFrac V E) g (unit g)`,
canonical embeddings `toOverlapLeft`/`toOverlapRight`, reduced-Jacobson closed-point extensionality for
morphisms out of `Spec B`, and adic-separated local-ring morphism extensionality.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti

namespace Lib.AlgebraicGeometry.Degeneration

section OverlapAlg

variable {V E : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Field E] [Algebra V E] [IsFractionRing V E]
  {g : ℕ}

/-- Two-chart overlap Laurent fraction algebra over `Polyannulus (DVRFrac V E) g (unit g)`. -/
abbrev LaurentAway₂ (h₁ h₂ : UnitTorusInt V E g) : Type :=
  LaurentFraction (Fin.elim0 : Fin 0 → Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g))
    ![h₁.1, h₂.1]

lemma isAffinoidAlgebra_laurentAway₂ (h₁ h₂ : UnitTorusInt V E g) :
    IsAffinoidAlgebra (DVRFrac V E) (LaurentAway₂ h₁ h₂) :=
  LaurentFraction.isAffinoidAlgebra (isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit _ g)) _ _

lemma isReduced_laurentAway₂ (h₁ h₂ : UnitTorusInt V E g) : IsReduced (LaurentAway₂ h₁ h₂) :=
  isReduced_of_isAffinoidSubdomainMap_unitPoly (DVRFrac V E) g
    (LaurentFraction.isAffinoidSubdomainMap (isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit _ g)))

lemma isJacobsonRing_laurentAway₂ (h₁ h₂ : UnitTorusInt V E g) :
    IsJacobsonRing (LaurentAway₂ h₁ h₂) :=
  (isAffinoidAlgebra_laurentAway₂ h₁ h₂).isJacobsonRing

/-- Canonical `DVRFrac V E`-algebra map `LaurentAway h₁ →ₐ LaurentAway₂ h₁ h₂`. -/
def toOverlapLeft (h₁ h₂ : UnitTorusInt V E g) :
    LaurentAway h₁ →ₐ[DVRFrac V E] LaurentAway₂ h₁ h₂ :=
  let hA := isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit (DVRFrac V E) g)
  let hB := isAffinoidAlgebra_laurentAway₂ (V := V) (E := E) h₁ h₂
  let ψ := IsScalarTower.toAlgHom (DVRFrac V E)
    (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) (LaurentAway₂ h₁ h₂)
  ((LaurentFraction.isAffinoidSubdomainMap hA (f := Fin.elim0)
      (g := fun _ : Fin 1 ↦ h₁.1)).existsUnique_algHom hB ψ (by
    rintro _ ⟨x, rfl⟩
    rw [mem_laurentDomain]
    refine ⟨fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩
    fin_cases j
    change 1 ≤ pointNorm (DVRFrac V E) (hB.maximalSpectrumComap ψ x) h₁.1
    rw [hB.pointNorm_maximalSpectrumComap ψ x]
    exact LaurentFraction.one_le_pointNorm_algebraMap hA x 0)).exists.choose

lemma toOverlapLeft_algebraMap (h₁ h₂ : UnitTorusInt V E g)
    (a : Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) :
    toOverlapLeft h₁ h₂ (algebraMap _ (LaurentAway h₁) a) = algebraMap _ (LaurentAway₂ h₁ h₂) a := by
  let hA := isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit (DVRFrac V E) g)
  let hB := isAffinoidAlgebra_laurentAway₂ (V := V) (E := E) h₁ h₂
  let ψ := IsScalarTower.toAlgHom (DVRFrac V E)
    (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) (LaurentAway₂ h₁ h₂)
  exact AlgHom.congr_fun ((LaurentFraction.isAffinoidSubdomainMap hA (f := Fin.elim0)
      (g := fun _ : Fin 1 ↦ h₁.1)).existsUnique_algHom hB ψ (by
    rintro _ ⟨x, rfl⟩
    rw [mem_laurentDomain]
    refine ⟨fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩
    fin_cases j
    change 1 ≤ pointNorm (DVRFrac V E) (hB.maximalSpectrumComap ψ x) h₁.1
    rw [hB.pointNorm_maximalSpectrumComap ψ x]
    exact LaurentFraction.one_le_pointNorm_algebraMap hA x 0)).exists.choose_spec a

/-- Canonical `DVRFrac V E`-algebra map `LaurentAway h₂ →ₐ LaurentAway₂ h₁ h₂`. -/
def toOverlapRight (h₁ h₂ : UnitTorusInt V E g) :
    LaurentAway h₂ →ₐ[DVRFrac V E] LaurentAway₂ h₁ h₂ :=
  let hA := isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit (DVRFrac V E) g)
  let hB := isAffinoidAlgebra_laurentAway₂ (V := V) (E := E) h₁ h₂
  let ψ := IsScalarTower.toAlgHom (DVRFrac V E)
    (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) (LaurentAway₂ h₁ h₂)
  ((LaurentFraction.isAffinoidSubdomainMap hA (f := Fin.elim0)
      (g := fun _ : Fin 1 ↦ h₂.1)).existsUnique_algHom hB ψ (by
    rintro _ ⟨x, rfl⟩
    rw [mem_laurentDomain]
    refine ⟨fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩
    fin_cases j
    change 1 ≤ pointNorm (DVRFrac V E) (hB.maximalSpectrumComap ψ x) h₂.1
    rw [hB.pointNorm_maximalSpectrumComap ψ x]
    exact LaurentFraction.one_le_pointNorm_algebraMap hA x 1)).exists.choose

lemma toOverlapRight_algebraMap (h₁ h₂ : UnitTorusInt V E g)
    (a : Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) :
    toOverlapRight h₁ h₂ (algebraMap _ (LaurentAway h₂) a) = algebraMap _ (LaurentAway₂ h₁ h₂) a := by
  let hA := isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit (DVRFrac V E) g)
  let hB := isAffinoidAlgebra_laurentAway₂ (V := V) (E := E) h₁ h₂
  let ψ := IsScalarTower.toAlgHom (DVRFrac V E)
    (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) (LaurentAway₂ h₁ h₂)
  exact AlgHom.congr_fun ((LaurentFraction.isAffinoidSubdomainMap hA (f := Fin.elim0)
      (g := fun _ : Fin 1 ↦ h₂.1)).existsUnique_algHom hB ψ (by
    rintro _ ⟨x, rfl⟩
    rw [mem_laurentDomain]
    refine ⟨fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩
    fin_cases j
    change 1 ≤ pointNorm (DVRFrac V E) (hB.maximalSpectrumComap ψ x) h₂.1
    rw [hB.pointNorm_maximalSpectrumComap ψ x]
    exact LaurentFraction.one_le_pointNorm_algebraMap hA x 1)).exists.choose_spec a

end OverlapAlg

section SchemeExt

private lemma basicOpen_le_of_maximalSpectrum_subset {B : Type} [CommRing B] [IsJacobsonRing B]
    {U : (Spec (.of B)).Opens} {s : B}
    (hmax : ∀ x : MaximalSpectrum B, ⟨x.asIdeal, x.isMaximal.isPrime⟩ ∈ PrimeSpectrum.basicOpen s →
      ⟨x.asIdeal, x.isMaximal.isPrime⟩ ∈ U) :
    PrimeSpectrum.basicOpen s ≤ U := by
  have hUc : IsClosed ({ p : PrimeSpectrum B | p ∉ U } : Set (PrimeSpectrum B)) :=
    U.isOpen.isClosed_compl
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hUc
  have hs_jac : s ∈ I.radical.jacobson := by
    change s ∈ sInf { m : Ideal B | I.radical ≤ m ∧ m.IsMaximal }
    rw [Ideal.mem_sInf]
    rintro m ⟨hIm, hm⟩
    by_contra hsm
    have hx : (⟨m, hm.isPrime⟩ : PrimeSpectrum B) ∈ PrimeSpectrum.basicOpen s := hsm
    have hmemU := hmax ⟨m, hm⟩ hx
    have hnot : (⟨m, hm.isPrime⟩ : PrimeSpectrum B) ∉ ({ p : PrimeSpectrum B | p ∉ U } : Set (PrimeSpectrum B)) :=
      fun hc ↦ hc hmemU
    rw [hI, PrimeSpectrum.mem_zeroLocus] at hnot
    exact hnot (Set.Subset.trans (SetLike.coe_subset_coe.mpr Ideal.le_radical) hIm)
  rw [IsJacobsonRing.out' I.radical (Ideal.radical_isRadical I)] at hs_jac
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hs_jac
  intro p hp
  by_contra hpU
  have hpZ : (p : PrimeSpectrum B) ∈ ({ p : PrimeSpectrum B | p ∉ U } : Set (PrimeSpectrum B)) := hpU
  rw [hI, PrimeSpectrum.mem_zeroLocus] at hpZ
  exact hp (p.isPrime.mem_of_pow_mem k (hpZ hk))

/-- Two scheme morphisms out of `Spec B` (`B` reduced Jacobson) agree if they agree at every
maximal-ideal quotient `Spec (B ⧸ m)`. -/
theorem specHom_eq_of_forall_maximalSpectrum {B : Type} [CommRing B] [IsReduced B] [IsJacobsonRing B]
    {X : Scheme} {f₁ f₂ : Spec (.of B) ⟶ X}
    (hpt : ∀ x : MaximalSpectrum B,
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk x.asIdeal)) ≫ f₁ =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk x.asIdeal)) ≫ f₂) :
    f₁ = f₂ := by
  have hcov : ∀ p : Spec (.of B), ∃ s : B, p ∈ PrimeSpectrum.basicOpen s ∧
      ∃ (W : X.Opens) (_ : IsAffineOpen W),
        PrimeSpectrum.basicOpen s ≤ f₁ ⁻¹ᵁ W ∧ PrimeSpectrum.basicOpen s ≤ f₂ ⁻¹ᵁ W := by
    intro p
    obtain ⟨_, ⟨W, hW_aff, rfl⟩, hpW, _⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (TopologicalSpace.Opens.mem_top (f₁ p)) (⊤ : X.Opens).isOpen
    have hW_aff' : IsAffineOpen W := hW_aff
    have hpU₁ : p ∈ f₁ ⁻¹ᵁ W := hpW
    obtain ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, hps, hsU₁⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hpU₁ (f₁ ⁻¹ᵁ W).isOpen
    refine ⟨s, hps, W, hW_aff', hsU₁, basicOpen_le_of_maximalSpectrum_subset fun x hx ↦ ?_⟩
    have hxU₁ : (⟨x.asIdeal, x.isMaximal.isPrime⟩ : PrimeSpectrum B) ∈ f₁ ⁻¹ᵁ W := hsU₁ hx
    let := Ideal.Quotient.field x.asIdeal
    let m0 : Spec (.of (B ⧸ x.asIdeal)) := IsLocalRing.closedPoint (B ⧸ x.asIdeal)
    have hm0 : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk x.asIdeal)) m0 =
        ⟨x.asIdeal, x.isMaximal.isPrime⟩ := by
      have hm0' : (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk x.asIdeal)) m0 : PrimeSpectrum B) =
          PrimeSpectrum.comap (Ideal.Quotient.mk x.asIdeal) m0 := rfl
      apply PrimeSpectrum.ext; apply Ideal.ext; intro a
      change a ∈ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk x.asIdeal)) m0 : PrimeSpectrum B).asIdeal ↔
        a ∈ x.asIdeal
      rw [hm0', PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
      rw [show (IsLocalRing.closedPoint (B ⧸ x.asIdeal)).asIdeal = ⊥ from
        IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    have hfx : f₁ ⟨x.asIdeal, x.isMaximal.isPrime⟩ = f₂ ⟨x.asIdeal, x.isMaximal.isPrime⟩ := by
      rw [← hm0, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hpt x]
    change f₂ ⟨x.asIdeal, x.isMaximal.isPrime⟩ ∈ W
    rw [← hfx]
    exact hxU₁
  choose s_of hps_of W_of hW_of hs1_of hs2_of using hcov
  have hcov_top : TopologicalSpace.IsOpenCover (fun p : Spec (.of B) ↦ PrimeSpectrum.basicOpen (s_of p)) :=
    top_le_iff.mp fun q _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨q, hps_of q⟩
  refine New.hom_ext_of_isOpenCover hcov_top fun p A t ht ↦ ?_
  let s := s_of p
  let W := W_of p
  let hW := hW_of p
  let ι_s : Spec (.of (Localization.Away s)) ⟶ Spec (.of B) :=
    Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away s)))
  have ht_range : Set.range t ⊆ Set.range ι_s := by
    rintro _ ⟨a, rfl⟩
    exact (PrimeSpectrum.localization_away_comap_range (Localization.Away s) s).ge
      (ht (TopologicalSpace.Opens.mem_top a))
  have ht_fac : IsOpenImmersion.lift ι_s t ht_range ≫ ι_s = t :=
    IsOpenImmersion.lift_fac ι_s t ht_range
  suffices hι : ι_s ≫ f₁ = ι_s ≫ f₂ by
    rw [← ht_fac, Category.assoc, Category.assoc, hι]
  have hrange : ∀ (f : Spec (.of B) ⟶ X), PrimeSpectrum.basicOpen s ≤ f ⁻¹ᵁ W →
      Set.range (ι_s ≫ f) ⊆ Set.range hW.fromSpec := by
    intro f hf
    rw [hW.range_fromSpec]
    rintro _ ⟨y, rfl⟩
    exact hf ((PrimeSpectrum.localization_away_comap_range (Localization.Away s) s).subset ⟨y, rfl⟩)
  let l₁ := IsOpenImmersion.lift hW.fromSpec (ι_s ≫ f₁) (hrange f₁ (hs1_of p))
  let l₂ := IsOpenImmersion.lift hW.fromSpec (ι_s ≫ f₂) (hrange f₂ (hs2_of p))
  have hl₁ : l₁ ≫ hW.fromSpec = ι_s ≫ f₁ := IsOpenImmersion.lift_fac _ _ _
  have hl₂ : l₂ ≫ hW.fromSpec = ι_s ≫ f₂ := IsOpenImmersion.lift_fac _ _ _
  suffices l₁ = l₂ by rw [← hl₁, ← hl₂, this]
  obtain ⟨φ₁, hφ₁⟩ := Spec.map_surjective l₁
  obtain ⟨φ₂, hφ₂⟩ := Spec.map_surjective l₂
  rw [← hφ₁, ← hφ₂]
  congr 1; apply CommRingCat.hom_ext; ext a
  rw [← sub_eq_zero]
  obtain ⟨⟨r, ⟨_, k, rfl⟩⟩, hmk⟩ := IsLocalization.surj (Submonoid.powers s) (φ₁.hom a - φ₂.hom a)
  dsimp only at hmk
  have hrs_jac : r * s ∈ (⊥ : Ideal B).jacobson := by
    change r * s ∈ sInf { m : Ideal B | ⊥ ≤ m ∧ m.IsMaximal }
    rw [Ideal.mem_sInf]
    rintro m ⟨_, hm⟩
    by_cases hsm : s ∈ m
    · exact m.mul_mem_left r hsm
    · let := Ideal.Quotient.field m
      have hunit : IsUnit (Ideal.Quotient.mk m s) :=
        isUnit_iff_ne_zero.mpr fun hz ↦ hsm (Ideal.Quotient.eq_zero_iff_mem.mp hz)
      let g_s : Localization.Away s →+* B ⧸ m := IsLocalization.Away.lift s hunit
      have hg_comp : g_s.comp (algebraMap B (Localization.Away s)) = Ideal.Quotient.mk m := by
        ext b; simp [g_s]
      have hspec_s : Spec.map (CommRingCat.ofHom g_s) ≫ ι_s =
          Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m)) := by
        dsimp [ι_s]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hg_comp]
      have heq_m : (Spec.map (CommRingCat.ofHom g_s) ≫ l₁) ≫ hW.fromSpec =
          (Spec.map (CommRingCat.ofHom g_s) ≫ l₂) ≫ hW.fromSpec := by
        rw [Category.assoc, Category.assoc, hl₁, hl₂, ← Category.assoc, ← Category.assoc, hspec_s]
        exact hpt ⟨m, hm⟩
      have hl_m : Spec.map (CommRingCat.ofHom g_s) ≫ l₁ =
          Spec.map (CommRingCat.ofHom g_s) ≫ l₂ := by
        have hrm : Set.range ((Spec.map (CommRingCat.ofHom g_s) ≫ l₁) ≫ hW.fromSpec) ⊆ Set.range hW.fromSpec := by
          rw [Category.assoc, hl₁]; rintro _ ⟨y, rfl⟩
          exact hrange f₁ (hs1_of p) ⟨Spec.map (CommRingCat.ofHom g_s) y, rfl⟩
        exact (IsOpenImmersion.lift_uniq hW.fromSpec _ hrm
          (Spec.map (CommRingCat.ofHom g_s) ≫ l₁) rfl).trans
          (IsOpenImmersion.lift_uniq hW.fromSpec _ hrm
            (Spec.map (CommRingCat.ofHom g_s) ≫ l₂) heq_m.symm).symm
      have hcomp_eq : (CommRingCat.ofHom g_s).hom.comp φ₁.hom =
          (CommRingCat.ofHom g_s).hom.comp φ₂.hom := by
        ext b
        have hspec_inj : φ₁ ≫ CommRingCat.ofHom g_s = φ₂ ≫ CommRingCat.ofHom g_s :=
          Spec.map_injective (by rw [Spec.map_comp, Spec.map_comp, hφ₁, hφ₂]; exact hl_m)
        exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hspec_inj) b
      have hdiff0 : g_s (φ₁.hom a - φ₂.hom a) = 0 := by
        rw [map_sub]
        change ((CommRingCat.ofHom g_s).hom.comp φ₁.hom) a -
          ((CommRingCat.ofHom g_s).hom.comp φ₂.hom) a = 0
        rw [hcomp_eq, sub_self]
      have hmul_m := congrArg g_s hmk
      rw [map_mul, hdiff0, zero_mul] at hmul_m
      symm at hmul_m
      change g_s (algebraMap B _ r) = 0 at hmul_m
      rw [← RingHom.comp_apply, hg_comp, Ideal.Quotient.eq_zero_iff_mem] at hmul_m
      exact m.mul_mem_right s hmul_m
  rw [IsJacobsonRing.out' ⊥ (Ideal.isRadical_bot_iff.mpr inferInstance), Ideal.mem_bot] at hrs_jac
  have hzero : algebraMap B (Localization.Away s) r = 0 := by
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s
    rw [← hu.mul_right_eq_zero, ← map_mul, show s * r = r * s from mul_comm s r, hrs_jac, map_zero]
  have hu_k : IsUnit (algebraMap B (Localization.Away s) (s ^ k)) := by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s).pow k
  rw [← hu_k.mul_left_eq_zero, hmk, hzero]

/-- Two morphisms out of `Spec O` (`O` local, `ϖ_O ∈ m_O`, `⋂ (ϖ_O^n) = 0`) agree if they agree
modulo `ϖ_O ^ (n + 1)` for all `n`. -/
theorem specLocalHom_eq_of_forall_mod_pow {O : Type} [CommRing O] [IsLocalRing O]
    (ϖ_O : O) (hmem : ϖ_O ∈ IsLocalRing.maximalIdeal O)
    (hsep : ∀ y : O, (∀ n : ℕ, y ∈ Ideal.span ({ϖ_O ^ (n + 1)} : Set O)) → y = 0)
    {X : Scheme} {p₁ p₂ : Spec (.of O) ⟶ X}
    (hmod : ∀ n : ℕ,
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({ϖ_O ^ (n + 1)} : Set O)))) ≫ p₁ =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({ϖ_O ^ (n + 1)} : Set O)))) ≫ p₂) :
    p₁ = p₂ := by
  let q₀ := Ideal.Quotient.mk (Ideal.span ({ϖ_O ^ (0 + 1)} : Set O))
  let m₀ : Ideal (O ⧸ Ideal.span ({ϖ_O ^ (0 + 1)} : Set O)) :=
    (IsLocalRing.maximalIdeal O).map q₀
  have hle0 : Ideal.span ({ϖ_O ^ (0 + 1)} : Set O) ≤ IsLocalRing.maximalIdeal O :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by simpa using hmem))
  have hm₀_comap : Ideal.comap q₀ m₀ = IsLocalRing.maximalIdeal O := by
    rw [Ideal.comap_map_of_surjective q₀ Ideal.Quotient.mk_surjective,
      show Ideal.comap q₀ ⊥ = Ideal.span ({ϖ_O ^ (0 + 1)} : Set O) from Ideal.mk_ker,
      sup_eq_left.mpr hle0]
  have hm₀_prime : m₀.IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by
        change RingHom.ker (Ideal.Quotient.mk (Ideal.span ({ϖ_O ^ (0 + 1)} : Set O))) ≤
          IsLocalRing.maximalIdeal O
        rw [Ideal.mk_ker]; exact hle0)
  let x₀ : Spec (.of (O ⧸ Ideal.span ({ϖ_O ^ (0 + 1)} : Set O))) := ⟨m₀, hm₀_prime⟩
  have hx₀_map : Spec.map (CommRingCat.ofHom q₀) x₀ = IsLocalRing.closedPoint O :=
    PrimeSpectrum.ext hm₀_comap
  have hclosed : p₁ (IsLocalRing.closedPoint O) = p₂ (IsLocalRing.closedPoint O) := by
    rw [← hx₀_map, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hmod 0]
  obtain ⟨_, ⟨W, hW_aff, rfl⟩, hp₁W, _⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (TopologicalSpace.Opens.mem_top (p₁ (IsLocalRing.closedPoint O))) (⊤ : X.Opens).isOpen
  have hW : IsAffineOpen W := hW_aff
  have hp₂W : p₂ (IsLocalRing.closedPoint O) ∈ W := hclosed ▸ hp₁W
  have hl₁ : New.LandsIn p₁ W := New.landsIn_iff_mem.mpr hp₁W
  have hl₂ : New.LandsIn p₂ W := New.landsIn_iff_mem.mpr hp₂W
  have hrf (f : Spec (.of O) ⟶ X) (hl : New.LandsIn f W) : Set.range f ⊆ Set.range hW.fromSpec := by
    rintro _ ⟨x, rfl⟩; rw [hW.range_fromSpec]; exact hl (TopologicalSpace.Opens.mem_top x)
  let l₁ := IsOpenImmersion.lift hW.fromSpec p₁ (hrf p₁ hl₁)
  let l₂ := IsOpenImmersion.lift hW.fromSpec p₂ (hrf p₂ hl₂)
  have hll : l₁ ≫ hW.fromSpec = p₁ := IsOpenImmersion.lift_fac hW.fromSpec p₁ (hrf p₁ hl₁)
  have hl2 : l₂ ≫ hW.fromSpec = p₂ := IsOpenImmersion.lift_fac hW.fromSpec p₂ (hrf p₂ hl₂)
  suffices l₁ = l₂ by rw [← hll, ← hl2, this]
  obtain ⟨φ₁, hφ₁⟩ := Spec.map_surjective l₁
  obtain ⟨φ₂, hφ₂⟩ := Spec.map_surjective l₂
  rw [← hφ₁, ← hφ₂]; congr 1; apply CommRingCat.hom_ext; ext a
  rw [← sub_eq_zero]
  refine hsep (φ₁.hom a - φ₂.hom a) fun n ↦ ?_
  let qn := Ideal.Quotient.mk (Ideal.span ({ϖ_O ^ (n + 1)} : Set O))
  have hln : Spec.map (CommRingCat.ofHom qn) ≫ l₁ = Spec.map (CommRingCat.ofHom qn) ≫ l₂ := by
    have hr1 : Set.range (Spec.map (CommRingCat.ofHom qn) ≫ p₁) ⊆ Set.range hW.fromSpec := by
      rintro _ ⟨y, rfl⟩; exact hrf p₁ hl₁ ⟨Spec.map (CommRingCat.ofHom qn) y, rfl⟩
    have h1 := IsOpenImmersion.lift_uniq hW.fromSpec _ hr1
      (Spec.map (CommRingCat.ofHom qn) ≫ l₁)
      (by rw [Category.assoc, IsOpenImmersion.lift_fac])
    have h2 := IsOpenImmersion.lift_uniq hW.fromSpec _ hr1
      (Spec.map (CommRingCat.ofHom qn) ≫ l₂)
      (by rw [Category.assoc, IsOpenImmersion.lift_fac, hmod n])
    exact h1.trans h2.symm
  rw [← hφ₁, ← hφ₂, ← Spec.map_comp, ← Spec.map_comp] at hln
  have hring := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hln)) a
  change qn (φ₁.hom a) = qn (φ₂.hom a) at hring
  exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hring, sub_self])

end SchemeExt

end Lib.AlgebraicGeometry.Degeneration
