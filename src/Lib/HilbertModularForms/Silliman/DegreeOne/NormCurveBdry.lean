module

public import Lib.Adelic.Hecke.ClassSums
public import Lib.HilbertModularForms.Silliman.DegreeOne.NormCurve
public import TauCeti.AlgebraicGeometry.Limits.Coproduct
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dominant
import Lib.HilbertModularForms.Geometry.Engine.InvariantOpenQuotient
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma1
import TauCeti.RingTheory.Valuation.ValuationRing.Basic

/-!
# Flatness and Unramified Cusp Boundary Immersion on `Y_mid` (`g = 1`)

Constructs:
1. Finite `(ZMod (pe * m))ˣ`-orbit set `CuspOrbits pe m` of `pe`-unramified cusps.
2. Cusp sections `cuspSectionMid C hcop_pe c : Spec (.of B.RLoc) ⟶ yMid B (dvd_mul_left m pe)`,
   pairwise disjointness (`cuspSectionMid_disjoint`), and `flat_yMid`.
3. Disjoint-union closed immersion `iBdryMid : (∐ c, Spec (.of B.RLoc)) ⟶ yMid B (dvd_mul_left m pe)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits CongruenceSubgroup IsLocalRing
  TauCeti TauCeti.AlgebraicGeometry TauCeti.InvariantQuotient TopologicalSpace
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped MatrixGroups nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section UnramifiedBoundary

variable {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

/-- Matrix candidates in `SL(2, ℤ)` representing `pe`-unramified cusps (`pe ∣ A 1 0`). -/
abbrev CuspCandidate (pe : ℕ) := {A : SL(2, ℤ) // (pe : ℤ) ∣ A 1 0}

private lemma mul_diagSL_row1 {N : ℕ} [NeZero N] (γ B : SL(2, ℤ)) (g : (ZMod N)ˣ)
    (hγ : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ = diagSL N g) :
    (((γ * B) 1 0 : ℤ) : ZMod N) = (g : ZMod N) * (B 1 0 : ℤ) ∧
    (((γ * B) 1 1 : ℤ) : ZMod N) = (g : ZMod N) * (B 1 1 : ℤ) := by
  have hm : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) (γ * B) =
      diagSL N g * Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) B := by
    rw [map_mul, hγ]
  constructor
  · have h := congrArg (fun M : SL(2, ZMod N) ↦ M 1 0) hm
    change (((γ * B) 1 0 : ℤ) : ZMod N) =
      (diagSL N g * Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) B) 1 0 at h
    rw [h, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [diagSL]
  · have h := congrArg (fun M : SL(2, ZMod N) ↦ M 1 1) hm
    change (((γ * B) 1 1 : ℤ) : ZMod N) =
      (diagSL N g * Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) B) 1 1 at h
    rw [h, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [diagSL]

private lemma cuspOrbitOfSL2Z_Gamma1_mul_diagSL {N : ℕ} [NeZero N] {γ B₁ B₂ : SL(2, ℤ)}
    {g : (ZMod N)ˣ}
    (hγ : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ = diagSL N g)
    (hB : (Gamma1 N).cuspOrbitOfSL2Z B₁ = (Gamma1 N).cuspOrbitOfSL2Z B₂) :
    (Gamma1 N).cuspOrbitOfSL2Z (γ * B₁) = (Gamma1 N).cuspOrbitOfSL2Z (γ * B₂) := by
  rw [cuspOrbitOfSL2Z_Gamma1_eq_iff] at hB ⊢
  obtain ⟨hc1, hd1⟩ := mul_diagSL_row1 γ B₁ g hγ
  obtain ⟨hc2, hd2⟩ := mul_diagSL_row1 γ B₂ g hγ
  obtain ⟨j, ⟨hc, hd⟩ | ⟨hc, hd⟩⟩ := hB
  · refine ⟨j, Or.inl ⟨?_, ?_⟩⟩
    · rw [hc2, hc1, hc]
    · rw [hd2, hd1, hd, hc1]; ring
  · refine ⟨j, Or.inr ⟨?_, ?_⟩⟩
    · rw [hc2, hc1, hc]; ring
    · rw [hd2, hd1, hd, hc1]; ring

def cuspOrbitSetoid (pe m : ℕ) [NeZero pe] [NeZero m] : Setoid (CuspCandidate pe) where
  r A₁ A₂ := ∃ (g : (ZMod (pe * m))ˣ) (γ : SL(2, ℤ)),
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (pe * m))) γ = diagSL (pe * m) g ∧
    (Gamma1 (pe * m)).cuspOrbitOfSL2Z (γ * A₁.1) = (Gamma1 (pe * m)).cuspOrbitOfSL2Z A₂.1
  iseqv :=
    { refl := fun A ↦ ⟨1, 1, by ext i j; fin_cases i <;> fin_cases j <;> simp [diagSL], by simp⟩
      symm := by
        rintro A₁ A₂ ⟨g, γ, hγ, h⟩
        have hγ_inv : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (pe * m))) γ⁻¹ =
            diagSL (pe * m) g⁻¹ := by
          rw [map_inv, hγ]
          exact inv_eq_of_mul_eq_one_left (by rw [← diagSL_mul, inv_mul_cancel, diagSL_one])
        refine ⟨g⁻¹, γ⁻¹, hγ_inv, ?_⟩
        have h' := cuspOrbitOfSL2Z_Gamma1_mul_diagSL hγ_inv h.symm
        simpa [← mul_assoc] using h'
      trans := by
        rintro A₁ A₂ A₃ ⟨g₁, γ₁, hγ₁, h1⟩ ⟨g₂, γ₂, hγ₂, h2⟩
        have hγ_mul : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (pe * m))) (γ₂ * γ₁) =
            diagSL (pe * m) (g₂ * g₁) := by
          rw [map_mul, hγ₂, hγ₁, ← diagSL_mul]
        refine ⟨g₂ * g₁, γ₂ * γ₁, hγ_mul, ?_⟩
        have h1' := cuspOrbitOfSL2Z_Gamma1_mul_diagSL hγ₂ h1
        rw [← mul_assoc] at h1'
        exact h1'.trans h2 }

/-- Finite set of `(ZMod (pe * m))ˣ`-orbits of `pe`-unramified `Γ₁(pe * m)`-cusps. -/
abbrev CuspOrbits (pe m : ℕ) [NeZero pe] [NeZero m] : Type :=
  Quotient (cuspOrbitSetoid pe m)

instance nonempty_cuspOrbits (pe m : ℕ) [NeZero pe] [NeZero m] : Nonempty (CuspOrbits pe m) :=
  ⟨Quotient.mk (cuspOrbitSetoid pe m) ⟨1, dvd_zero _⟩⟩

instance fintype_cuspOrbits (pe m : ℕ) [NeZero pe] [NeZero m] : Fintype (CuspOrbits pe m) := by
  let f : CuspCandidate pe → ZMod (pe * m) × ZMod (pe * m) :=
    fun A ↦ ((A.1 1 0 : ℤ), (A.1 1 1 : ℤ))
  let g : Set.range f → CuspOrbits pe m :=
    fun y ↦ Quotient.mk (cuspOrbitSetoid pe m) y.2.choose
  have hsurj : Function.Surjective g := fun c ↦ by
    obtain ⟨A, rfl⟩ := Quotient.mk_surjective c
    refine ⟨⟨f A, ⟨A, rfl⟩⟩, Quotient.sound ⟨1, 1,
      by ext i j; fin_cases i <;> fin_cases j <;> simp [diagSL], ?_⟩⟩
    rw [one_mul, cuspOrbitOfSL2Z_Gamma1_eq_iff]
    have hsp := (⟨A, rfl⟩ : f A ∈ Set.range f).choose_spec
    refine ⟨0, Or.inl ⟨?_, ?_⟩⟩
    · exact (congrArg Prod.fst hsp).symm
    · simpa using (congrArg Prod.snd hsp).symm
  exact @Fintype.ofFinite _ (Finite.of_surjective g hsurj)

/-- Chosen `SL(2, ℤ)` representative of an orbit `c : CuspOrbits pe m`. -/
def CuspOrbits.rep {pe m : ℕ} [NeZero pe] [NeZero m] (c : CuspOrbits pe m) : SL(2, ℤ) :=
  (Quotient.out (s := cuspOrbitSetoid pe m) c).1

theorem CuspOrbits.hrep {pe m : ℕ} [NeZero pe] [NeZero m] (c : CuspOrbits pe m) :
    (pe : ℤ) ∣ c.rep 1 0 :=
  (Quotient.out (s := cuspOrbitSetoid pe m) c).2

/-- Cusp section `Spec (.of B.RLoc) ⟶ yMid B (dvd_mul_left m pe)` attached to orbit `c`. -/
def cuspSectionMid {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (c : CuspOrbits pe m) :
    Spec (.of B.RLoc) ⟶ yMid B (dvd_mul_left m pe) :=
  cuspMor C hcop_pe c.rep c.hrep ≫ yMidProj B (dvd_mul_left m pe)

theorem cuspSectionMid_over {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe)
    (c : CuspOrbits pe m) :
    cuspSectionMid C hcop_pe c ≫ (yMid B (dvd_mul_left m pe) ↘ Spec (.of B.RLoc)) = 𝟙 _ := by
  rw [cuspSectionMid, Category.assoc, yMidProj_over, cuspMor_over]

private theorem stalk_Spec_dvr_isDomain_and_valuationRing (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (y : Spec (.of O)) :
    IsDomain ((Spec (.of O)).presheaf.stalk y) ∧ ValuationRing ((Spec (.of O)).presheaf.stalk y) := by
  let U : (Spec (.of O)).Opens := ⊤
  have hU : IsAffineOpen U := isAffineOpen_top (Spec (.of O))
  have _ := hU.isLocalization_stalk ⟨y, trivial⟩
  let eO : O ≃+* Γ(Spec (.of O), U) := (Scheme.ΓSpecIso (.of O)).symm.commRingCatIsoToRingEquiv
  let pO : Ideal O := (hU.primeIdealOf ⟨y, trivial⟩).asIdeal.comap eO.toRingHom
  have _ : pO.IsPrime := Ideal.IsPrime.comap _
  have heq : pO.primeCompl.map eO.toRingHom = (hU.primeIdealOf ⟨y, trivial⟩).asIdeal.primeCompl := by
    ext x
    refine ⟨fun ⟨a, ha, hax⟩ hx ↦ ha (by
        show a ∈ Ideal.comap eO.toRingHom (hU.primeIdealOf ⟨y, trivial⟩).asIdeal
        rw [Ideal.mem_comap, hax]
        exact hx),
      fun hx ↦ ⟨eO.symm x, fun (h : eO.symm x ∈ pO) ↦ hx (by
        rw [Ideal.mem_comap] at h
        simpa [eO] using h), eO.apply_symm_apply x⟩⟩
  let _ := (Spec (.of O)).presheaf.algebra_section_stalk (U := U) ⟨y, trivial⟩
  let e_loc : Localization.AtPrime pO ≃+* ((Spec (.of O)).presheaf.stalk y) :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime pO)
      ((Spec (.of O)).presheaf.stalk y) eO heq
  have hdom_loc : IsDomain (Localization.AtPrime pO) :=
    IsLocalization.isDomain_localization pO.primeCompl_le_nonZeroDivisors
  have hval_loc : ValuationRing (Localization.AtPrime pO) := by
    by_cases hp0 : pO = ⊥
    · rw [ValuationRing.iff_dvd_total]
      refine ⟨fun a b ↦ ?_⟩
      by_cases ha : a = 0
      · exact Or.inr ⟨0, by simp [ha]⟩
      · rcases IsLocalization.mk'_surjective pO.primeCompl a with ⟨⟨r, s⟩, hsr⟩
        dsimp only at hsr
        have hr0 : r ≠ 0 := fun h0 ↦ ha (by rw [← hsr, h0, IsLocalization.mk'_zero])
        have hrp : r ∈ pO.primeCompl := fun hr ↦ hr0 (by simpa [hp0] using hr)
        have hu_r : IsUnit (algebraMap O (Localization.AtPrime pO) r) :=
          IsLocalization.map_units _ ⟨r, hrp⟩
        have hs_unit : IsUnit (IsLocalization.mk' (Localization.AtPrime pO) (1 : O) s) :=
          IsUnit.of_mul_eq_one (algebraMap O (Localization.AtPrime pO) s.1)
            ((IsLocalization.mk'_spec (Localization.AtPrime pO) (1 : O) s).trans (map_one _))
        have ha_unit : IsUnit a := by
          rw [← hsr, IsLocalization.mk'_eq_mul_mk'_one]
          exact hu_r.mul hs_unit
        exact Or.inl ha_unit.dvd
    · have : IsDiscreteValuationRing (Localization.AtPrime pO) :=
        IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O hp0 _
      exact inferInstance
  have hdom : IsDomain ((Spec (.of O)).presheaf.stalk y) :=
    e_loc.symm.toMulEquiv.isDomain (Localization.AtPrime pO)
  have hval : ValuationRing ((Spec (.of O)).presheaf.stalk y) := by
    rw [ValuationRing.iff_dvd_total]
    refine ⟨fun a b ↦ ?_⟩
    rcases (ValuationRing.iff_dvd_total.mp hval_loc).total (e_loc.symm a) (e_loc.symm b) with h | h
    · exact Or.inl (by simpa using map_dvd e_loc.toRingHom h)
    · exact Or.inr (by simpa using map_dvd e_loc.toRingHom h)
  exact ⟨hdom, hval⟩

theorem flat_yMid {pe : ℕ} [NeZero pe] (B : RLocCyclotomicBridge p hm hcop E)
    (hcop_pe : Nat.Coprime m pe) :
    Flat (yMid B (dvd_mul_left m pe) ↘ Spec (.of B.RLoc)) := by
  let C := mkCuspLocalLiftBridge B (dvd_mul_left m pe)
  have h1 (y : Spec (.of B.RLoc)) : IsDomain ((Spec (.of B.RLoc)).presheaf.stalk y) :=
    (stalk_Spec_dvr_isDomain_and_valuationRing B.RLoc y).1
  have h2 (y : Spec (.of B.RLoc)) : ValuationRing ((Spec (.of B.RLoc)).presheaf.stalk y) :=
    (stalk_Spec_dvr_isDomain_and_valuationRing B.RLoc y).2
  have hsec := cuspSectionMid_over C hcop_pe (Classical.arbitrary _)
  have hsurj : Function.Surjective (yMid B (dvd_mul_left m pe) ↘ Spec (.of B.RLoc)) := fun y ↦
    ⟨cuspSectionMid C hcop_pe (Classical.arbitrary _) y, by
      rw [← Scheme.Hom.comp_apply, hsec]
      rfl⟩
  have hdom : IsDominant (yMid B (dvd_mul_left m pe) ↘ Spec (.of B.RLoc)) := ⟨hsurj.denseRange⟩
  exact Scheme.Hom.flat_of_isDominant_of_valuationRing _

instance isClosedImmersion_cuspSectionMid {pe : ℕ} [NeZero pe]
    {B : RLocCyclotomicBridge p hm hcop E} (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (hcop_pe : Nat.Coprime m pe) (c : CuspOrbits pe m) :
    IsClosedImmersion (cuspSectionMid C hcop_pe c) :=
  (cuspSectionMid C hcop_pe c).isClosedImmersion_of_comp_eq_id (cuspSectionMid_over C hcop_pe c)

theorem cuspSectionMid_disjoint {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hN3 : 3 ≤ pe * m)
    (hcop_pe : Nat.Coprime m pe) {c₁ c₂ : CuspOrbits pe m} (hc : c₁ ≠ c₂) :
    Disjoint (Set.range (cuspSectionMid C hcop_pe c₁)) (Set.range (cuspSectionMid C hcop_pe c₂)) := by
  rw [Set.disjoint_iff]
  rintro y ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩
  apply hc
  have hz_eq : z₁ = z₂ := by
    have h1 := congrArg (yMid B (dvd_mul_left m pe) ↘ Spec (.of B.RLoc)) (hz₁.trans hz₂.symm)
    rw [← Scheme.Hom.comp_apply, cuspSectionMid_over,
      ← Scheme.Hom.comp_apply, cuspSectionMid_over] at h1
    exact h1
  subst hz_eq
  have hproj : yMidProj B (dvd_mul_left m pe) (cuspMor C hcop_pe c₁.rep c₁.hrep z₁) =
      yMidProj B (dvd_mul_left m pe) (cuspMor C hcop_pe c₂.rep c₂.hrep z₁) :=
    hz₁.trans hz₂.symm
  obtain ⟨g, hg⟩ := exists_orbit_eq_of_projection_eq (yZeroAut B (dvd_mul_left m pe))
    (hasInvariantAffineCover_yZero B (dvd_mul_left m pe)) hproj
  obtain ⟨γ, hγ⟩ := exists_sl2z_lift_diagSL (pe * m) g
  have hcomp := congrArg (fun φ : Spec (.of B.RLoc) ⟶ yZero B (dvd_mul_left m pe) ↦ φ z₁)
    (cuspMor_comp_yZeroAut C hcop_pe c₁.rep γ c₁.hrep hγ)
  have hcusp : cuspMor C hcop_pe c₂.rep c₂.hrep z₁ =
      cuspMor C hcop_pe (γ * c₁.rep) (dvd_left_mul_diagSL c₁.hrep hγ) z₁ := by
    rw [hg]; exact hcomp
  let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
    (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
  let ev1 := cuspEvalHom C hcop_pe (γ * c₁.rep) (dvd_left_mul_diagSL c₁.hrep hγ)
  let ev2 := cuspEvalHom C hcop_pe c₂.rep c₂.hrep
  have hcusp' : projectiveLineNormalization.ιInfinity B.RLoc (jUnit (dvd_mul_left m pe))
        (Spec.map (CommRingCat.ofHom ev2.toRingHom) z₁) =
      projectiveLineNormalization.ιInfinity B.RLoc (jUnit (dvd_mul_left m pe))
        (Spec.map (CommRingCat.ofHom ev1.toRingHom) z₁) := by
    simpa only [cuspMor, ev1, ev2, Scheme.Hom.comp_apply] using hcusp
  have hspec : Spec.map (CommRingCat.ofHom ev2.toRingHom) z₁ =
      Spec.map (CommRingCat.ofHom ev1.toRingHom) z₁ :=
    (projectiveLineNormalization.ιInfinity B.RLoc
      (jUnit (dvd_mul_left m pe))).isOpenEmbedding.injective hcusp'
  have hres : ∀ x, IsLocalRing.residue B.RLoc (ev1 x) = IsLocalRing.residue B.RLoc (ev2 x) := fun x ↦ by
    let f₀ := x - algebraMap B.RLoc _ (ev1 x)
    have hmem1 : ev1 f₀ ∈ z₁.asIdeal := by
      have hz0 : ev1 f₀ = 0 := by
        dsimp only [f₀]
        rw [map_sub, ev1.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
      rw [hz0]
      exact z₁.asIdeal.zero_mem
    have hmem2 : ev2 f₀ ∈ z₁.asIdeal := by
      change f₀ ∈ (Spec.map (CommRingCat.ofHom ev2.toRingHom) z₁).asIdeal
      rw [hspec]
      exact hmem1
    have hmax : ev2 f₀ ∈ maximalIdeal B.RLoc :=
      IsLocalRing.le_maximalIdeal z₁.isPrime.ne_top hmem2
    have hsub : ev2 f₀ = ev2 x - ev1 x := by
      dsimp only [f₀]
      rw [map_sub, ev2.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    rw [hsub] at hmax
    have hz0 : IsLocalRing.residue B.RLoc (ev2 x) - IsLocalRing.residue B.RLoc (ev1 x) = 0 := by
      rw [← map_sub]
      exact (IsLocalRing.residue_eq_zero_iff _).mpr hmax
    exact (sub_eq_zero.mp hz0).symm
  have horb := cuspOrbitOfSL2Z_Gamma1_eq_of_cuspEvalHom_residue_eq B C hN3 hcop_pe
    (γ * c₁.rep) c₂.rep (dvd_left_mul_diagSL c₁.hrep hγ) c₂.hrep hres
  have hq1 : c₁ = Quotient.mk (cuspOrbitSetoid pe m) (Quotient.out (s := cuspOrbitSetoid pe m) c₁) :=
    (Quotient.out_eq (s := cuspOrbitSetoid pe m) c₁).symm
  have hq2 : c₂ = Quotient.mk (cuspOrbitSetoid pe m) (Quotient.out (s := cuspOrbitSetoid pe m) c₂) :=
    (Quotient.out_eq (s := cuspOrbitSetoid pe m) c₂).symm
  rw [hq1, hq2]
  exact Quotient.sound ⟨g, γ, hγ, horb⟩

/-- Disjoint-union closed boundary morphism `∐ c, Spec (.of B.RLoc) ⟶ yMid`. -/
def iBdryMid {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe) :
    (∐ fun _ : CuspOrbits pe m ↦ Spec (.of B.RLoc)) ⟶ yMid B (dvd_mul_left m pe) :=
  Limits.Sigma.desc (cuspSectionMid C hcop_pe)

theorem iBdryMid_over {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hcop_pe : Nat.Coprime m pe) :
    iBdryMid C hcop_pe ≫ (yMid B (dvd_mul_left m pe) ↘ Spec (.of B.RLoc)) =
      Limits.Sigma.desc (fun _ ↦ 𝟙 _) := by
  refine Limits.Sigma.hom_ext _ _ fun c ↦ ?_
  rw [← Category.assoc, iBdryMid, Limits.Sigma.ι_comp_desc, Limits.Sigma.ι_comp_desc,
    cuspSectionMid_over]

theorem isClosedImmersion_iBdryMid {pe : ℕ} [NeZero pe] {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe)) (hN3 : 3 ≤ pe * m)
    (hcop_pe : Nat.Coprime m pe) :
    IsClosedImmersion (iBdryMid C hcop_pe) := by
  let W (c : CuspOrbits pe m) : (yMid B (dvd_mul_left m pe)).Opens :=
    ⟨(⋃ (c' : CuspOrbits pe m) (_ : c' ≠ c), Set.range (cuspSectionMid C hcop_pe c'))ᶜ,
      isOpen_compl_iff.mpr <| isClosed_iUnion_of_finite fun c' ↦
        isClosed_iUnion_of_finite fun _ ↦
          (cuspSectionMid C hcop_pe c').isClosedEmbedding.isClosed_range⟩
  have hcov : ⨆ c : CuspOrbits pe m, W c = ⊤ := by
    refine top_unique fun y _ ↦ Opens.mem_iSup.mpr ?_
    by_cases hy : ∃ c₀, y ∈ Set.range (cuspSectionMid C hcop_pe c₀)
    · obtain ⟨c₀, hc₀⟩ := hy
      refine ⟨c₀, ?_⟩
      change y ∈ (⋃ (c' : CuspOrbits pe m) (_ : c' ≠ c₀),
        Set.range (cuspSectionMid C hcop_pe c'))ᶜ
      rw [Set.mem_compl_iff, Set.mem_iUnion]
      rintro ⟨c', hc'⟩
      rw [Set.mem_iUnion] at hc'
      obtain ⟨hne, hc''⟩ := hc'
      exact (cuspSectionMid_disjoint C hN3 hcop_pe hne).notMem_of_mem_left hc'' hc₀
    · obtain ⟨c₀⟩ := nonempty_cuspOrbits pe m
      refine ⟨c₀, ?_⟩
      change y ∈ (⋃ (c' : CuspOrbits pe m) (_ : c' ≠ c₀),
        Set.range (cuspSectionMid C hcop_pe c'))ᶜ
      rw [Set.mem_compl_iff, Set.mem_iUnion]
      rintro ⟨c', hc'⟩
      rw [Set.mem_iUnion] at hc'
      obtain ⟨_, hc''⟩ := hc'
      exact hy ⟨c', hc''⟩
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion) W hcov fun c ↦ ?_
  have hpre : iBdryMid C hcop_pe ⁻¹ᵁ W c =
      (Limits.Sigma.ι (fun _ : CuspOrbits pe m ↦ Spec (.of B.RLoc)) c).opensRange := by
    ext x
    obtain ⟨c', z, rfl⟩ := TauCeti.AlgebraicGeometry.sigmaι_jointly_surjective _ x
    change (Limits.Sigma.ι (fun _ : CuspOrbits pe m ↦ Spec (.of B.RLoc)) c' ≫ iBdryMid C hcop_pe) z ∈
        W c ↔
      (Limits.Sigma.ι (fun _ : CuspOrbits pe m ↦ Spec (.of B.RLoc)) c') z ∈
        Set.range (Limits.Sigma.ι (fun _ : CuspOrbits pe m ↦ Spec (.of B.RLoc)) c)
    rw [iBdryMid, Limits.Sigma.ι_comp_desc,
      TauCeti.AlgebraicGeometry.sigmaι_apply_mem_range_sigmaι_iff]
    rw [show (cuspSectionMid C hcop_pe c' z ∈ W c) =
      (cuspSectionMid C hcop_pe c' z ∈ (⋃ (c'' : CuspOrbits pe m) (_ : c'' ≠ c),
        Set.range (cuspSectionMid C hcop_pe c''))ᶜ) from rfl]
    rw [Set.mem_compl_iff, Set.mem_iUnion]
    constructor
    · intro h
      by_contra hne
      exact h ⟨c', Set.mem_iUnion.mpr ⟨hne, z, rfl⟩⟩
    · rintro rfl ⟨c'', hc''⟩
      rw [Set.mem_iUnion] at hc''
      obtain ⟨hne, w, hw⟩ := hc''
      exact (cuspSectionMid_disjoint C hN3 hcop_pe hne).notMem_of_mem_left ⟨w, hw⟩ ⟨z, rfl⟩
  have hsub : Set.range (cuspSectionMid C hcop_pe c) ⊆ Set.range (W c).ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    simp only [W, Opens.coe_mk, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    intro c' hne ⟨w, hw⟩
    exact (cuspSectionMid_disjoint C hN3 hcop_pe hne).notMem_of_mem_left ⟨w, hw⟩ ⟨z, rfl⟩
  let sW : Spec (.of B.RLoc) ⟶ W c := IsOpenImmersion.lift (W c).ι (cuspSectionMid C hcop_pe c) hsub
  have hsW : sW ≫ (W c).ι = cuspSectionMid C hcop_pe c := IsOpenImmersion.lift_fac _ _ _
  have hsq : Limits.Sigma.ι (fun _ : CuspOrbits pe m ↦ Spec (.of B.RLoc)) c ≫ iBdryMid C hcop_pe =
      sW ≫ (W c).ι := by
    rw [iBdryMid, Limits.Sigma.ι_comp_desc, hsW]
  have _ : IsClosedImmersion (sW ≫ (W c).ι) := hsW ▸ isClosedImmersion_cuspSectionMid C hcop_pe c
  have _ : IsClosedImmersion sW := IsClosedImmersion.of_comp sW (W c).ι
  have hι : (W c).ι.opensRange = W c := TopologicalSpace.Opens.ext (Scheme.Opens.range_ι (W c))
  have hpre' : iBdryMid C hcop_pe ⁻¹ᵁ (W c).ι.opensRange =
      (Limits.Sigma.ι (fun _ : CuspOrbits pe m ↦ Spec (.of B.RLoc)) c).opensRange := by
    rw [hι]; exact hpre
  have hres : IsClosedImmersion (iBdryMid C hcop_pe ∣_ (W c).ι.opensRange) :=
    (MorphismProperty.arrow_mk_iso_iff @IsClosedImmersion
      (Scheme.Hom.morphismRestrictArrowIso (iBdryMid C hcop_pe) sW hsq hpre')).mpr
        inferInstance
  rwa [hι] at hres

end UnramifiedBoundary

end Lib.HilbertModularForms.Silliman.DegreeOne
