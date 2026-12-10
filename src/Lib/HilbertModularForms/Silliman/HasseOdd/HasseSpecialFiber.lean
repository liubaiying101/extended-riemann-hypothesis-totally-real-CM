module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.Integrality
public import Lib.HilbertModularForms.Geometry.Engine.RMQExpansionMap
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.SplitIfs

/-!
# Special-Fiber Hasse Invariant and Uniformizer Congruences

Provides:
1. `sfU_k`, `sfU_k_hom`, `sfU_k_hom_comp`: canonical open locus `U_k := sfι⁻¹(U_{O_unr})` inside
   `Y_k = (specialFiber S.OUnr pkg.toBase_unr).left` and its lift `U_k ⟶ U_{O_unr}`.
2. `charP_residueField_of_mem_maximalIdeal` & `specialFiberOpen_natCast_eq_zero`: `CharP κ(O) p`
   and `(p : Γ(U_k, ⊤)) = 0` whenever `(p : O) ∈ maximalIdeal O`.
3. `mem_span_uniformizer_of_residue_eq_one` & `formalRingQ0_sub_one_mem_span_uniformizer`:
   residue `= 1` implies `x - 1 ∈ Ideal.span {ϖ}` in `O` and `FormalRingQ0 M U hU O`.
4. `globalHassePow_tate_eq_one`: wraps `globalCartierHassePow` and its `q`-expansion
   `= (0, fun _ ↦ 1)` and constant term `= 1` on `U_k`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing Limits
  NumberField TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.RMModuli New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.HasseOdd

section SpecialFiberOpen

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r}
  {hpad : RMHasPadding F r 1} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r)}
  {M_T m_cyc p : ℕ} [NeZero M_T] [NeZero m_cyc] [Fact p.Prime]
  {G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M_T m_cyc}
  {hpD : ¬ p ∣ (Nat.card (RMLevelIndex P e (r * r * n)) * M_T * m_cyc)}
  [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M_T * m_cyc)]
  {S : LocalCompletionSetup (M_T * m_cyc)
    (Nat.card (RMLevelIndex P e (r * r * n)) * M_T * m_cyc) p hpD}

/-- Open abelian locus `U_k := (specialFiberι S.OUnr pkg.toBase_unr)⁻¹(pkg.U_unr)` inside `Y_k`. -/
def sfU_k (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S) :
    (specialFiber S.OUnr pkg.toBase_unr).left.Opens :=
  specialFiberι S.OUnr pkg.toBase_unr ⁻¹ᵁ pkg.U_unr

/-- Canonical morphism `U_k ⟶ U_{O_unr}` induced by `specialFiberι`. -/
def sfU_k_hom (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S) :
    (sfU_k pkg).toScheme ⟶ pkg.U_unr.toScheme :=
  IsOpenImmersion.lift pkg.U_unr.ι ((sfU_k pkg).ι ≫ specialFiberι S.OUnr pkg.toBase_unr)
    (fun _ ⟨y, hy⟩ ↦ hy ▸ ⟨⟨specialFiberι S.OUnr pkg.toBase_unr y.1, y.2⟩, rfl⟩)

/-- Compatibility `sfU_k_hom pkg ≫ pkg.U_unr.ι = (sfU_k pkg).ι ≫ specialFiberι`. -/
@[reassoc]
theorem sfU_k_hom_comp (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S) :
    sfU_k_hom pkg ≫ pkg.U_unr.ι = (sfU_k pkg).ι ≫ specialFiberι S.OUnr pkg.toBase_unr :=
  IsOpenImmersion.lift_fac _ _ _

end SpecialFiberOpen

section ResidueCharPAndUniformizer

/-- If `(p : O) ∈ maximalIdeal O` for a prime `p`, then `ResidueField O` has characteristic `p`. -/
theorem charP_residueField_of_mem_maximalIdeal {O : Type*} [CommRing O] [IsLocalRing O]
    (p : ℕ) [hp : Fact p.Prime] (hp_mem : (p : O) ∈ maximalIdeal O) :
    CharP (ResidueField O) p := by
  have hp_zero : (p : ResidueField O) = 0 := by
    rw [← map_natCast (residue O) p, ← RingHom.mem_ker, ker_residue]
    exact hp_mem
  refine ⟨fun n ↦ ⟨fun hn ↦ ?_, fun hdvd ↦ by
    obtain ⟨k, rfl⟩ := hdvd
    rw [Nat.cast_mul, hp_zero, zero_mul]⟩⟩
  by_contra hndvd
  have hcop : Nat.Coprime p n := hp.out.coprime_iff_not_dvd.mpr hndvd
  have hab := Nat.gcd_eq_gcd_ab p n
  have h1 : (p : ResidueField O) * (p.gcdA n : ResidueField O) +
      (n : ResidueField O) * (p.gcdB n : ResidueField O) = (1 : ResidueField O) := by
    have hcast : ((p : ℤ) * p.gcdA n + (n : ℤ) * p.gcdB n : ℤ) = (p.gcd n : ℤ) := hab.symm
    have hres := congrArg (Int.cast : ℤ → ResidueField O) hcast
    rw [hcop.gcd_eq_one, Nat.cast_one, Int.cast_one] at hres
    simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hres
  rw [hp_zero, hn, zero_mul, zero_mul, add_zero] at h1
  exact zero_ne_one h1

/-- `(p : Γ(U_k, ⊤)) = 0` on any scheme `U_k ⟶ Spec (ResidueField O)` when `(p : O) ∈ maximalIdeal O`. -/
theorem specialFiberOpen_natCast_eq_zero {O : Type} [CommRing O] [IsLocalRing O]
    (p : ℕ) [Fact p.Prime] (hp_mem : (p : O) ∈ maximalIdeal O)
    {U_k : Scheme.{0}} (toSpecK : U_k ⟶ Spec (.of (ResidueField O))) :
    (p : Γ(U_k, ⊤)) = 0 := by
  have : CharP (ResidueField O) p := charP_residueField_of_mem_maximalIdeal p hp_mem
  have hS : (p : Γ(Spec (.of (ResidueField O)), ⊤)) = 0 := by
    have h0 : (p : ResidueField O) = 0 := CharP.cast_eq_zero _ p
    have hmap := congrArg (Scheme.ΓSpecIso (.of (ResidueField O))).inv h0
    simpa only [map_natCast, map_zero] using hmap
  exact Scheme.natCast_eq_zero_of_hom toSpecK hS

/-- In a DVR `O` with irreducible `ϖ`, `residue O x = 1` implies `x - 1 ∈ Ideal.span {ϖ}`. -/
theorem mem_span_uniformizer_of_residue_eq_one {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ)
    {x : O} (hx : residue O x = 1) : x - 1 ∈ Ideal.span {ϖ} := by
  rw [← hϖ.maximalIdeal_eq, ← ker_residue (R := O), RingHom.mem_ker, map_sub, map_one, hx, sub_self]

/-- In `FormalRingQ0 M U hU O` over a DVR `O` with irreducible `ϖ`, if `formalRingQ0Map ... (residue O) q = 1`
then `q - 1 ∈ Ideal.span {formalRingQ0Const M U hU ϖ}`. -/
theorem formalRingQ0_sub_one_mem_span_uniformizer {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (U : Subgroup (𝓞 F)ˣ)
    (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ϖ : O} (hϖ : Irreducible ϖ) {q : FormalRingQ0 M U hU O}
    (hq : formalRingQ0Map M U hU (residue O) q = 1) :
    q - 1 ∈ Ideal.span {formalRingQ0Const M U hU ϖ} := by
  classical
  have hcoeff_dvd : ∀ ν : PosSupport M, ϖ ∣ (q.1 - 1).coeff ν := fun ν ↦ by
    have hν := congrArg (fun z : FormalRingQ0 M U hU (ResidueField O) ↦ z.1.coeff ν) hq
    change residue O (q.1.coeff ν) = (1 : FormalQSeries F M (ResidueField O)).coeff ν at hν
    have hsub0 : residue O ((q.1 - 1).coeff ν) = 0 := by
      have h1 : (1 : FormalQSeries F M (ResidueField O)).coeff ν =
          residue O ((1 : FormalQSeries F M O).coeff ν) := by
        change (if ν = PosSupport.zero M then 1 else 0) =
          residue O (if ν = PosSupport.zero M then (1 : O) else 0)
        split_ifs <;> simp
      change residue O (q.1.coeff ν - (1 : FormalQSeries F M O).coeff ν) = 0
      rw [map_sub, hν, h1, sub_self]
    rw [← RingHom.mem_ker, ker_residue, hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hsub0
    exact hsub0
  choose c hc using hcoeff_dvd
  refine Ideal.mem_span_singleton.mpr ⟨⟨⟨c⟩, fun u ↦ FormalQSeries.ext (funext fun ν ↦ ?_)⟩,
      Subtype.ext <| FormalQSeries.ext <| funext fun ν ↦ ?_⟩
  · apply mul_left_cancel₀ hϖ.ne_zero
    change ϖ * c (PosSupport.smulUnit (u.1⁻¹) (inv_mem (hU u.2)) ν) = ϖ * c ν
    rw [← hc (PosSupport.smulUnit (u.1⁻¹) (inv_mem (hU u.2)) ν), ← hc ν]
    have hq1 := congrArg (fun s : FormalQSeries F M O ↦ s.coeff ν) (q.2 u)
    have h1 := congrArg (fun s : FormalQSeries F M O ↦ s.coeff ν)
      ((1 : FormalRingQ0 M U hU O).2 u)
    change (q.1.coeff (PosSupport.smulUnit (u.1⁻¹) (inv_mem (hU u.2)) ν) -
        (1 : FormalQSeries F M O).coeff (PosSupport.smulUnit (u.1⁻¹) (inv_mem (hU u.2)) ν)) =
      q.1.coeff ν - (1 : FormalQSeries F M O).coeff ν
    change q.1.coeff (PosSupport.smulUnit (u.1⁻¹) (inv_mem (hU u.2)) ν) = q.1.coeff ν at hq1
    change (1 : FormalQSeries F M O).coeff (PosSupport.smulUnit (u.1⁻¹) (inv_mem (hU u.2)) ν) =
        (1 : FormalQSeries F M O).coeff ν at h1
    rw [hq1, h1]
  · change (q.1 - 1).coeff ν = (FormalQSeries.constHom ϖ * ⟨c⟩).coeff ν
    rw [hc ν]
    change ϖ * c ν = ∑ p ∈ posPairs M ν, (if p.1 = PosSupport.zero M then ϖ else 0) * c p.2
    rw [Finset.sum_eq_single (PosSupport.zero M, ν)]
    · simp
    · rintro ⟨x, y⟩ hxy hne
      by_cases hx : x = PosSupport.zero M
      · exfalso; apply hne
        have hsum : x.1 + y.1 = ν.1 := FormalQSeries.mem_posPairs.mp hxy
        rw [hx] at hsum
        exact Prod.ext hx (Subtype.ext (by simpa [PosSupport.zero] using hsum))
      · simp [hx]
    · intro hnot; exact (hnot (FormalQSeries.mem_posPairs.mpr (by simp [PosSupport.zero]))).elim

end ResidueCharPAndUniformizer

section SpecialFiberHasse

/-- Powers `H_k^n` on `U_k` constructed from `AbelianCartierHasseData` have `tateChartEval = 1`
and `q`-expansion `(0, fun _ ↦ 1)` with all constant terms `= 1`. -/
theorem globalHassePow_tate_eq_one {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (k : Type) [CommRing k] [CharP k p] {g : ℕ} (hg : g = Module.finrank ℚ F)
    (U_k : NarrowClassGroup F → Scheme.{0})
    (hUk : ∀ c, (p : Γ(U_k c, ⊤)) = 0) (A : ∀ c, AbelianScheme (U_k c))
    [∀ c, SmoothOfRelativeDimension g (A c).toOver.hom] (ω : ∀ c, InvertibleSheaf (U_k c))
    (D : ∀ c, AbelianCartierHasseData p (hUk c) g (A c) (ω c))
    (f : ∀ c, Spec (.of (FormalRingQ0 (P.t c) NumberField.totallyPositiveIntegerUnits le_rfl k)) ⟶
      U_k c)
    (i : ∀ c, (D c).ι) (hf : ∀ c, ⊤ ≤ (f c) ⁻¹ᵁ (D c).opens (i c))
    (htate : ∀ c, ((D c).cartierMat (i c)).map
        ((Scheme.ΓSpecIso _).hom.hom.comp ((f c).appLE ((D c).opens (i c)) ⊤ (hf c)).hom) =
      hg ▸ tateCartierMatrix F
        (FormalRingQ0 (P.t c) NumberField.totallyPositiveIntegerUnits le_rfl k) p)
    (n : ℕ) :
    (∀ c, tateChartEval (ω c) (D c).toInvertibleTrivCover (n * (p - 1)) (f c) (i c) (hf c)
      (globalCartierHassePow (D c) n) = 1) ∧
    formalTupleToQExp P k (fun c ↦
      (tateChartEval (ω c) (D c).toInvertibleTrivCover (n * (p - 1)) (f c) (i c) (hf c)
        (globalCartierHassePow (D c) n)).1) = (0, fun _ ↦ 1) ∧
    ∀ c, FormalQSeries.constCoeffHom
      (tateChartEval (ω c) (D c).toInvertibleTrivCover (n * (p - 1)) (f c) (i c) (hf c)
        (globalCartierHassePow (D c) n)).1 = 1 := by
  refine ⟨fun c ↦ ?_, qexp_globalCartierHassePow_eq_one P p k hg U_k hUk A ω D f i hf htate n⟩
  have : CharP (FormalRingQ0 (P.t c) NumberField.totallyPositiveIntegerUnits le_rfl k) p :=
    charP_formalRingQ0 _ _ _ k p
  exact tateChartEval_globalCartierHassePow_eq_one (D c) n (f c) (i c) (hf c) hg (htate c)

end SpecialFiberHasse

end Lib.HilbertModularForms.Silliman.HasseOdd
