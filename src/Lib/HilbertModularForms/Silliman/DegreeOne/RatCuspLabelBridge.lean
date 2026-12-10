module

public import Lib.HilbertModularForms.Geometry.Engine.CuspPUnramBasis
public import Lib.HilbertModularForms.Silliman.DegreeOne.RatCuspLabelHelpers
public import Lib.HilbertModularForms.Silliman.DegreeOne.RatPrimeToIdele
import Lib.HilbertModularForms.Geometry.Engine.RMCuspAdmissibilityBridge
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Cusp-Label Bridge `Gamma1CuspsUnram pe m ≃ CuspPUnramFin p 𝔫` (`g = 1`, `#6`)

Establishes:
1. `cuspLabelEquiv`: canonical bijection `Gamma1CuspsUnram pe m ≃ CuspPUnramFin p 𝔫` sending
   `[A] ↦ mkAdelicCusp 𝔫 (diagEmb (mapGL ℚ A)⁻¹)` whenever `pe = p^e`, `m.Coprime p`, and
   `Ideal.absNorm 𝔫.1 = pe * m`.
2. `cuspLabelEquiv_smul` and `cuspLabelEquiv_symm_mul_scalarGL`: diamond equivariance relating
   the `(ZMod (pe * m))ˣ` action on `Gamma1CuspsUnram pe m` to right multiplication by
   `scalarGL (primeToIdele 𝔫 𝔞)` via `ratNarrowRayEquivZModOfEq`.
3. `cuspLabelEquiv_kappa` and `diamondCusp_sl2zToAdelicGL`: exact compatibility between the
   `ℤˣ`-cocycle `cuspKappa` and `borelSign` in odd weights.
4. `C_pkSpace_equiv_gamma1CuspsUnram_pi`: `R`-linear isomorphism
   `C_pkSpace p k 𝔫 R ≃ₗ[R] (Gamma1CuspsUnram pe m → R)` via evaluation at `sl2zToAdelicGL z.rep`.
-/

@[expose] public section

noncomputable section

open CongruenceSubgroup IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Matrix.SpecialLinearGroup NumberField TauCeti
  TauCeti.GlobalNumberFields
open Lib.HilbertGalois.Rational Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open scoped Matrix MatrixGroups nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section CuspLabelEquiv

def cuspLabelToFun {p pe m : ℕ} [NeZero pe] [NeZero m] {𝔫 : (Ideal (𝓞 ℚ))⁰}
    (hpe_pow : ∃ e : ℕ, pe = p ^ e) (hcop : Nat.Coprime m p)
    (hN : Ideal.absNorm 𝔫.1 = pe * m) :
    Gamma1CuspsUnram pe m → CuspPUnramFin p 𝔫 :=
  Quotient.lift
    (fun A ↦ ⟨mkAdelicCusp 𝔫 (sl2zToAdelicGL A.1),
      (mkAdelicCusp_sl2zToAdelicGL_mem_CuspPUnram_iff hpe_pow hcop hN A.1).mpr A.2⟩)
    (fun A₁ A₂ h ↦ Subtype.ext
      ((mkAdelicCusp_sl2zToAdelicGL_eq_iff hN A₁.1 A₂.1).mpr h))

/-- Canonical bijection between classical `pe`-unramified `Γ₁(pe * m)`-cusps and adelic
`p`-unramified cusps `CuspPUnramFin p 𝔫` over `ℚ`. -/
def cuspLabelEquiv {p pe m : ℕ} [NeZero pe] [NeZero m] {𝔫 : (Ideal (𝓞 ℚ))⁰}
    (hpe_pow : ∃ e : ℕ, pe = p ^ e) (hcop : Nat.Coprime m p)
    (hN : Ideal.absNorm 𝔫.1 = pe * m) :
    Gamma1CuspsUnram pe m ≃ CuspPUnramFin p 𝔫 :=
  Equiv.ofBijective (cuspLabelToFun hpe_pow hcop hN)
    ⟨by
      intro z₁ z₂ h
      induction z₁ using Quotient.inductionOn with | h A₁ => ?_
      induction z₂ using Quotient.inductionOn with | h A₂ => ?_
      exact Quotient.sound
        ((mkAdelicCusp_sl2zToAdelicGL_eq_iff hN A₁.1 A₂.1).mp (congrArg Subtype.val h)),
     by
      rintro ⟨c, hc⟩
      induction c using Quotient.inductionOn with | h g => ?_
      let 𝒜 := cuspRepOfGL ratDefaultPolData 𝔫 g
      obtain ⟨A, b, hb, hAb⟩ := exists_sl2z_mul_borelPlus_of_gl2plus 𝒜.det_pos
      have hmk : mkAdelicCusp 𝔫 (sl2zToAdelicGL A) = mkAdelicCusp 𝔫 g := by
        have h1 : mkAdelicCusp 𝔫 (sl2zToAdelicGL A) = 𝒜.toCusp ratDefaultPolData 𝔫 := by
          refine Quotient.sound ⟨b⁻¹, inv_mem hb, 1, one_mem _, ?_⟩
          simp only [cuspRepToGL, rat_componentRep_default, mul_one, sl2zToAdelicGL,
            hAb, mul_inv_rev, map_mul]
        exact h1.trans (cuspRepOfGL_toCusp ratDefaultPolData 𝔫 g)
      have hA10 : (pe : ℤ) ∣ A 1 0 :=
        (mkAdelicCusp_sl2zToAdelicGL_mem_CuspPUnram_iff hpe_pow hcop hN A).mp (hmk.symm ▸ hc)
      exact ⟨Quotient.mk (gamma1CuspSetoid pe m) ⟨A, hA10⟩, Subtype.ext hmk⟩⟩

lemma cuspLabelEquiv_mk {p pe m : ℕ} [NeZero pe] [NeZero m] {𝔫 : (Ideal (𝓞 ℚ))⁰}
    (hpe_pow : ∃ e : ℕ, pe = p ^ e) (hcop : Nat.Coprime m p)
    (hN : Ideal.absNorm 𝔫.1 = pe * m) (A : CuspCandidate pe) :
    (cuspLabelEquiv hpe_pow hcop hN (Quotient.mk (gamma1CuspSetoid pe m) A)).1 =
      mkAdelicCusp 𝔫 (sl2zToAdelicGL A.1) := rfl

lemma cuspLabelEquiv_apply {p pe m : ℕ} [NeZero pe] [NeZero m] {𝔫 : (Ideal (𝓞 ℚ))⁰}
    (hpe_pow : ∃ e : ℕ, pe = p ^ e) (hcop : Nat.Coprime m p)
    (hN : Ideal.absNorm 𝔫.1 = pe * m) (z : Gamma1CuspsUnram pe m) :
    (cuspLabelEquiv hpe_pow hcop hN z).1 = mkAdelicCusp 𝔫 (sl2zToAdelicGL z.rep) := by
  conv_lhs => rw [← z.mk_rep]
  rfl

lemma cuspLabelEquiv_symm_mk {p pe m : ℕ} [NeZero pe] [NeZero m] {𝔫 : (Ideal (𝓞 ℚ))⁰}
    (hpe_pow : ∃ e : ℕ, pe = p ^ e) (hcop : Nat.Coprime m p)
    (hN : Ideal.absNorm 𝔫.1 = pe * m) (A : CuspCandidate pe)
    (hA : mkAdelicCusp 𝔫 (sl2zToAdelicGL A.1) ∈ CuspPUnram p 𝔫) :
    (cuspLabelEquiv hpe_pow hcop hN).symm ⟨mkAdelicCusp 𝔫 (sl2zToAdelicGL A.1), hA⟩ =
      Quotient.mk (gamma1CuspSetoid pe m) A :=
  (cuspLabelEquiv hpe_pow hcop hN).injective (by rw [Equiv.apply_symm_apply]; rfl)

lemma scalarGL_comm_rat (z : 𝔸ᶠ[𝓞 ℚ, ℚ]ˣ) (g : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) :
    g * scalarGL z = scalarGL z * g := by
  apply Units.ext; apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [scalarGL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

lemma diagEmb_scalar_eq_scalarGL_rat (r : ℚˣ) :
    diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) r) = scalarGL (unitEmbedding (𝓞 ℚ) ℚ r) := by
  apply Units.ext; apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [diagEmb, scalarGL, unitEmbedding, Matrix.algebraMap_eq_diagonal]

lemma scalar_mem_BorelPlus_rat (r : ℚˣ) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) r ∈ BorelPlus ℚ := by
  refine ⟨?_, by simp⟩
  rw [mem_GL2Plus_iff, show ((Matrix.GeneralLinearGroup.scalar (Fin 2) r).det : ℚ) = (r : ℚ) ^ 2 by
    simp [Matrix.GeneralLinearGroup.det_scalar], NumberField.isTotallyPositive_iff]
  intro w _; change 0 < realEmb w ((r : ℚ) ^ 2); rw [map_pow]; exact sq_pos_of_ne_zero (by simp)

lemma borelSign_scalar_of_pos_rat (k : ℤ) (R : Type*) [Ring R] {r : ℚˣ} (hr : 0 < (r : ℚ)) :
    borelSign k R (Matrix.GeneralLinearGroup.scalar (Fin 2) r) = 1 := by
  unfold borelSign; simp [hr]

private lemma lift_diagSL_of_eq {𝔫 : (Ideal (𝓞 ℚ))⁰} {N : ℕ} [NeZero N]
    (hN : Ideal.absNorm 𝔫.1 = N) (x : NarrowRayClassGroup 𝔫) {γ : SL(2, ℤ)}
    (hγ : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ =
      diagSL N (ratNarrowRayEquivZModOfEq 𝔫 hN x)) :
    ((γ 1 0 : ℤ) : ZMod (Ideal.absNorm 𝔫.1)) = 0 ∧
    ((γ 1 1 : ℤ) : ZMod (Ideal.absNorm 𝔫.1)) = (ratNarrowRayEquivZMod 𝔫 x : ZMod _) := by
  subst hN
  have h10 := congrArg (fun M : SL(2, ZMod (Ideal.absNorm 𝔫.1)) ↦ M 1 0) hγ
  have h11 := congrArg (fun M : SL(2, ZMod (Ideal.absNorm 𝔫.1)) ↦ M 1 1) hγ
  exact ⟨by simpa [diagSL] using h10, by simpa [diagSL, ratNarrowRayEquivZModOfEq] using h11⟩

/-- Double-coset decomposition of `sl2zToAdelicGL z.rep * scalarGL (primeToIdele 𝔫 𝔞)` with explicit
Borel sign matching `cuspKappa`. -/
theorem sl2zToAdelicGL_mul_scalarGL_decomp {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m]
    {𝔫 : (Ideal (𝓞 ℚ))⁰} (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (hN : Ideal.absNorm 𝔫.1 = pe * m)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (z : Gamma1CuspsUnram pe m) :
    ∃ (b : GL (Fin 2) ℚ) (u : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]),
      b ∈ BorelPlus ℚ ∧ u ∈ K1 𝔫 ∧
      sl2zToAdelicGL z.rep * scalarGL (primeToIdele 𝔫 𝔞) =
        diagEmb b * sl2zToAdelicGL
          ((ratNarrowRayEquivZModOfEq 𝔫 hN (rayClassMk (narrowRayModulus 𝔫) 𝔞))⁻¹ • z).rep * u ∧
      ∀ {k : ℤ} (_hk : Odd k) (R : Type*) [Ring R],
        borelSign k R b =
          ((cuspKappa (ratNarrowRayEquivZModOfEq 𝔫 hN (rayClassMk (narrowRayModulus 𝔫) 𝔞)) z : ℤ) :
            R) := by
  set a := ratNarrowRayEquivZModOfEq 𝔫 hN (rayClassMk (narrowRayModulus 𝔫) 𝔞)
  obtain ⟨r, w, hr_pos, _, hpr, hK1⟩ := rat_primeToIdele_decomp 𝔫 𝔞
  obtain ⟨γ, hγ⟩ := exists_sl2z_lift_diagSL (pe * m) a
  obtain ⟨hγ10, hγ11⟩ := lift_diagSL_of_eq hN (rayClassMk (narrowRayModulus 𝔫) 𝔞) hγ
  have hu₀ : diagEmb (mapGL ℚ γ) * scalarGL w ∈ K1 𝔫 := hK1 γ hγ10 hγ11
  have hstep1 : sl2zToAdelicGL z.rep * scalarGL (primeToIdele 𝔫 𝔞) =
      diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) r) *
        sl2zToAdelicGL (γ * z.rep) * (diagEmb (mapGL ℚ γ) * scalarGL w) := by
    rw [hpr, map_mul, ← diagEmb_scalar_eq_scalarGL_rat, ← mul_assoc,
      show sl2zToAdelicGL z.rep * diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) r) =
        diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) r) * sl2zToAdelicGL z.rep by
        rw [diagEmb_scalar_eq_scalarGL_rat, scalarGL_comm_rat]]
    simp only [sl2zToAdelicGL, map_mul, mul_inv_rev, map_inv]; group
  have horb : (Gamma1 (pe * m)).cuspOrbitOfSL2Z (γ * z.rep) =
      (Gamma1 (pe * m)).cuspOrbitOfSL2Z ((a⁻¹ • z).rep) := by
    have hs := smul_mk_gamma1CuspsUnram a⁻¹ ⟨z.rep, z.hrep⟩ (γ := γ) (by simpa using hγ)
    rw [Gamma1CuspsUnram.mk_rep] at hs
    exact Quotient.exact (hs.symm.trans (Gamma1CuspsUnram.mk_rep _).symm)
  obtain ⟨b₁, u₁, hb₁, hu₁, hstep2, hsign₁⟩ := sl2zToAdelicGL_decomp_of_cuspOrbit_eq hN
    (three_le_mul_of_hpe m Fact.out hpe) (γ * z.rep) ((a⁻¹ • z).rep)
    (not_irreg4_of_hpe Fact.out hpe ⟨_, (a⁻¹ • z).hrep⟩) horb
  have hkap : cuspKappa a z = cuspSgn (pe * m) (γ * z.rep) ((a⁻¹ • z).rep) :=
    cuspKappa_eq_cuspSgn_any z hγ
  refine ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) r * b₁,
    u₁ * (diagEmb (mapGL ℚ γ) * scalarGL w),
    mul_mem (scalar_mem_BorelPlus_rat r) hb₁, mul_mem hu₁ hu₀, ?_, fun {k} hk R _ ↦ ?_⟩
  · rw [hstep1, hstep2, map_mul]; group
  · have hZ : borelSign k ℤ (Matrix.GeneralLinearGroup.scalar (Fin 2) r * b₁) =
        (cuspKappa a z : ℤ) := by
      rw [borelSign_mul k ℤ (scalar_mem_BorelPlus_rat r) hb₁,
        borelSign_scalar_of_pos_rat k ℤ hr_pos, one_mul, hsign₁ hk ℤ, Int.cast_id, hkap]
    have hcast : ∀ x : GL (Fin 2) ℚ, borelSign k R x = ((borelSign k ℤ x : ℤ) : R) := fun x ↦ by
      unfold borelSign; split_ifs <;> simp
    rw [hcast, hZ]

/-- Diamond equivariance of `cuspLabelEquiv`: right multiplication by `scalarGL (primeToIdele 𝔫 𝔞)`
acts on `Gamma1CuspsUnram pe m` by `(ratNarrowRayEquivZModOfEq 𝔫 hN [𝔞])⁻¹`. -/
theorem cuspLabelEquiv_smul {p pe m : ℕ} [NeZero pe] [NeZero m] {𝔫 : (Ideal (𝓞 ℚ))⁰}
    (hpe_pow : ∃ e : ℕ, pe = p ^ e) (hcop : Nat.Coprime m p) (hN : Ideal.absNorm 𝔫.1 = pe * m)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (z : Gamma1CuspsUnram pe m) :
    (cuspLabelEquiv hpe_pow hcop hN
      ((ratNarrowRayEquivZModOfEq 𝔫 hN (rayClassMk (narrowRayModulus 𝔫) 𝔞))⁻¹ • z)).1 =
      mkAdelicCusp 𝔫 (sl2zToAdelicGL z.rep * scalarGL (primeToIdele 𝔫 𝔞)) := by
  set a := ratNarrowRayEquivZModOfEq 𝔫 hN (rayClassMk (narrowRayModulus 𝔫) 𝔞)
  obtain ⟨r, w, _, _, hpr, hK1⟩ := rat_primeToIdele_decomp 𝔫 𝔞
  obtain ⟨γ, hγ⟩ := exists_sl2z_lift_diagSL (pe * m) a
  obtain ⟨hγ10, hγ11⟩ := lift_diagSL_of_eq hN (rayClassMk (narrowRayModulus 𝔫) 𝔞) hγ
  have hu₀ : diagEmb (mapGL ℚ γ) * scalarGL w ∈ K1 𝔫 := hK1 γ hγ10 hγ11
  have hsm : a⁻¹ • z = Quotient.mk (gamma1CuspSetoid pe m)
      ⟨γ * z.rep, dvd_left_mul_diagSL z.hrep (by simpa using hγ)⟩ := by
    conv_lhs => rw [← z.mk_rep]
    exact smul_mk_gamma1CuspsUnram a⁻¹ ⟨z.rep, z.hrep⟩ (by simpa using hγ)
  rw [hsm, cuspLabelEquiv_mk]
  refine Quotient.sound ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) r, scalar_mem_BorelPlus_rat r,
    diagEmb (mapGL ℚ γ) * scalarGL w, hu₀, ?_⟩
  rw [hpr, map_mul, ← diagEmb_scalar_eq_scalarGL_rat, ← mul_assoc,
    show sl2zToAdelicGL z.rep * diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) r) =
      diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) r) * sl2zToAdelicGL z.rep by
      rw [diagEmb_scalar_eq_scalarGL_rat, scalarGL_comm_rat]]
  simp only [sl2zToAdelicGL, map_mul, mul_inv_rev, map_inv]; group

/-- Inverse-side diamond equivariance of `cuspLabelEquiv` on arbitrary adelic elements `g`. -/
theorem cuspLabelEquiv_symm_mul_scalarGL {p pe m : ℕ} [NeZero pe] [NeZero m]
    {𝔫 : (Ideal (𝓞 ℚ))⁰} (hpe_pow : ∃ e : ℕ, pe = p ^ e) (hcop : Nat.Coprime m p)
    (hN : Ideal.absNorm 𝔫.1 = pe * m) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
    (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫) :
    (cuspLabelEquiv hpe_pow hcop hN).symm ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ =
      (ratNarrowRayEquivZModOfEq 𝔫 hN (rayClassMk (narrowRayModulus 𝔫) 𝔞))⁻¹ •
        (cuspLabelEquiv hpe_pow hcop hN).symm ⟨mkAdelicCusp 𝔫 g, hg⟩ := by
  set z := (cuspLabelEquiv hpe_pow hcop hN).symm ⟨mkAdelicCusp 𝔫 g, hg⟩
  apply (cuspLabelEquiv hpe_pow hcop hN).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  rw [cuspLabelEquiv_smul hpe_pow hcop hN 𝔞 z]
  have hz : mkAdelicCusp 𝔫 (sl2zToAdelicGL z.rep) = mkAdelicCusp 𝔫 g := by
    rw [← cuspLabelEquiv_apply hpe_pow hcop hN z, Equiv.apply_symm_apply]
  obtain ⟨b, hb, u, hu, hbu⟩ := Quotient.exact hz.symm
  refine Quotient.sound ⟨b, hb, u, hu, ?_⟩
  rw [hbu, mul_assoc, scalarGL_comm_rat, ← mul_assoc, ← mul_assoc]

/-- Sign compatibility (`cuspKappa ↔ borelSign`): for any Borel-`K₁(𝔫)` witness relating
`sl2zToAdelicGL z.rep * scalarGL (primeToIdele 𝔫 𝔞)` to `sl2zToAdelicGL (a⁻¹ • z).rep`,
`borelSign k R b` equals `cuspKappa a z` in odd weight `k`. -/
theorem cuspLabelEquiv_kappa {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m]
    {𝔫 : (Ideal (𝓞 ℚ))⁰} (hpe_pow : ∃ e : ℕ, pe = p ^ e) (hcop : Nat.Coprime m p)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (hN : Ideal.absNorm 𝔫.1 = pe * m)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (z : Gamma1CuspsUnram pe m)
    {b : GL (Fin 2) ℚ} (hb : b ∈ BorelPlus ℚ) {u : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]} (hu : u ∈ K1 𝔫)
    (heq : sl2zToAdelicGL z.rep * scalarGL (primeToIdele 𝔫 𝔞) =
      diagEmb b * sl2zToAdelicGL
        ((ratNarrowRayEquivZModOfEq 𝔫 hN (rayClassMk (narrowRayModulus 𝔫) 𝔞))⁻¹ • z).rep * u)
    {k : ℤ} (hk : Odd k) (R : Type*) [Ring R] :
    borelSign k R b =
      ((cuspKappa (ratNarrowRayEquivZModOfEq 𝔫 hN (rayClassMk (narrowRayModulus 𝔫) 𝔞)) z : ℤ) :
        R) := by
  set a := ratNarrowRayEquivZModOfEq 𝔫 hN (rayClassMk (narrowRayModulus 𝔫) 𝔞)
  obtain ⟨b₁, u₁, hb₁, hu₁, heq₁, hsign₁⟩ := sl2zToAdelicGL_mul_scalarGL_decomp hpe hN 𝔞 z
  set g₂ := sl2zToAdelicGL (a⁻¹ • z).rep
  have hg₂ : mkAdelicCusp 𝔫 g₂ ∈ CuspPUnram p 𝔫 :=
    (mkAdelicCusp_sl2zToAdelicGL_mem_CuspPUnram_iff hpe_pow hcop hN _).mpr (a⁻¹ • z).hrep
  have hstab : diagEmb (b₁⁻¹ * b) * g₂ * (u * u₁⁻¹) = g₂ := by
    rw [map_mul, map_inv]
    have h12 : diagEmb b * g₂ * u = diagEmb b₁ * g₂ * u₁ := heq.symm.trans heq₁
    calc (diagEmb b₁)⁻¹ * diagEmb b * g₂ * (u * u₁⁻¹)
        = (diagEmb b₁)⁻¹ * (diagEmb b * g₂ * u) * u₁⁻¹ := by group
      _ = (diagEmb b₁)⁻¹ * (diagEmb b₁ * g₂ * u₁) * u₁⁻¹ := by rw [h12]
      _ = g₂ := by group
  have hadm : IsAdmissibleWeight p 1 𝔫 ℤ :=
    Or.inr (Or.inr (rat_hpos_of_hpe hpe_pow hcop hpe hN))
  have hev : Even (k - ((1 : ℕ) : ℤ)) := by
    obtain ⟨t, rfl⟩ := hk; exact ⟨t, by push_cast; ring⟩
  have hs := borelSign_eq_one_of_stabilizes_cuspPUnram (R := ℤ) (R' := ℤ) hadm hev hg₂
    (mul_mem (inv_mem hb₁) hb) (mul_mem hu (inv_mem hu₁)) hstab
  rw [borelSign_mul k ℤ (inv_mem hb₁) hb, borelSign_inv_eq b₁ hb₁] at hs
  have hZ : borelSign k ℤ b = borelSign k ℤ b₁ := by
    calc borelSign k ℤ b
        = (borelSign k ℤ b₁ * borelSign k ℤ b₁) * borelSign k ℤ b := by
            rw [← sq, borelSign_sq, one_mul]
      _ = borelSign k ℤ b₁ * (borelSign k ℤ b₁ * borelSign k ℤ b) := by ring
      _ = borelSign k ℤ b₁ := by rw [hs, mul_one]
  have hcast : ∀ x : GL (Fin 2) ℚ, borelSign k R x = ((borelSign k ℤ x : ℤ) : R) := fun x ↦ by
    unfold borelSign; split_ifs <;> simp
  rw [hcast, hZ, hsign₁ hk ℤ, Int.cast_id]

/-- Evaluation of `diamondCusp 𝔫 𝔞 R φ` at `sl2zToAdelicGL z.rep` matches the `cuspKappa`-twisted
action on `Gamma1CuspsUnram pe m → R` for odd `k`. -/
theorem diamondCusp_sl2zToAdelicGL {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m]
    {𝔫 : (Ideal (𝓞 ℚ))⁰} (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (hN : Ideal.absNorm 𝔫.1 = pe * m)
    {k : ℤ} (hk : Odd k) {R : Type*} [CommRing R]
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ] → R} (hφ : φ ∈ C_pkSpace p k 𝔫 R)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (z : Gamma1CuspsUnram pe m) :
    diamondCusp 𝔫 𝔞 R φ (sl2zToAdelicGL z.rep) =
      (cuspKappa (ratNarrowRayEquivZModOfEq 𝔫 hN (rayClassMk (narrowRayModulus 𝔫) 𝔞)) z : ℤ) •
        φ (sl2zToAdelicGL
          ((ratNarrowRayEquivZModOfEq 𝔫 hN (rayClassMk (narrowRayModulus 𝔫) 𝔞))⁻¹ • z).rep) := by
  obtain ⟨b, u, hb, hu, heq, hsign⟩ := sl2zToAdelicGL_mul_scalarGL_decomp hpe hN 𝔞 z
  change φ (sl2zToAdelicGL z.rep * scalarGL (primeToIdele 𝔫 𝔞)) = _
  rw [heq, hφ.2.1 _ u hu, hφ.2.2 _ b hb, hsign hk R, zsmul_eq_mul]

/-- Canonical `R`-linear isomorphism `C_pkSpace p k 𝔫 R ≃ₗ[R] (Gamma1CuspsUnram pe m → R)` given by
evaluating at the `SL(2, ℤ)` cusp representatives `sl2zToAdelicGL z.rep`. -/
def C_pkSpace_equiv_gamma1CuspsUnram_pi {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m]
    {𝔫 : (Ideal (𝓞 ℚ))⁰} (hpe_pow : ∃ e : ℕ, pe = p ^ e) (hcop : Nat.Coprime m p)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (hN : Ideal.absNorm 𝔫.1 = pe * m)
    {k : ℤ} (hk : Odd k) (R : Type) [CommRing R] :
    C_pkSpace p k 𝔫 R ≃ₗ[R] (Gamma1CuspsUnram pe m → R) := by
  have hadm : IsAdmissibleWeight p 1 𝔫 R :=
    Or.inr (Or.inr (rat_hpos_of_hpe hpe_pow hcop hpe hN))
  have hev : Even (k - ((1 : ℕ) : ℤ)) := by
    obtain ⟨t, rfl⟩ := hk; exact ⟨t, by push_cast; ring⟩
  let eC := C_pkSpace_equiv_cuspPUnram_pi hadm hev
  let eL := cuspLabelEquiv hpe_pow hcop hN
  have hrep_eq (z : Gamma1CuspsUnram pe m) :
      (adelicCuspSetoid ℚ 𝔫).r (eL z).1.out (sl2zToAdelicGL z.rep) :=
    Quotient.exact ((Quotient.out_eq (eL z).1).trans (cuspLabelEquiv_apply hpe_pow hcop hN z))
  let sgn (z : Gamma1CuspsUnram pe m) : R := borelSign k R (hrep_eq z).choose
  have hsq (z : Gamma1CuspsUnram pe m) : sgn z * sgn z = 1 := by
    rw [← sq]; exact borelSign_sq k R _
  let toFun : C_pkSpace p k 𝔫 R →ₗ[R] (Gamma1CuspsUnram pe m → R) :=
    { toFun := fun φ z ↦ φ.1 (sl2zToAdelicGL z.rep)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrel (φ : C_pkSpace p k 𝔫 R) (z : Gamma1CuspsUnram pe m) :
      toFun φ z = sgn z * eC φ (eL z) := by
    obtain ⟨hb, u, hu, hbu⟩ := (hrep_eq z).choose_spec
    change φ.1 (sl2zToAdelicGL z.rep) = sgn z * φ.1 (eL z).1.out
    rw [hbu, φ.2.2.1 _ u hu, φ.2.2.2 _ _ hb]
  refine LinearEquiv.ofBijective toFun ⟨fun φ₁ φ₂ h ↦ ?_, fun v ↦ ?_⟩
  · apply eC.injective; funext c
    obtain ⟨z, rfl⟩ := eL.surjective c
    have hz : sgn z * eC φ₁ (eL z) = sgn z * eC φ₂ (eL z) := by
      rw [← hrel, ← hrel]; exact congrFun h z
    have hmul := congrArg (sgn z * ·) hz
    simpa only [← mul_assoc, hsq z, one_mul] using hmul
  · refine ⟨eC.symm (fun c ↦ sgn (eL.symm c) * v (eL.symm c)), funext fun z ↦ ?_⟩
    rw [hrel, eC.apply_symm_apply, eL.symm_apply_apply, ← mul_assoc, hsq z, one_mul]

lemma C_pkSpace_equiv_gamma1CuspsUnram_pi_apply {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m]
    {𝔫 : (Ideal (𝓞 ℚ))⁰} (hpe_pow : ∃ e : ℕ, pe = p ^ e) (hcop : Nat.Coprime m p)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (hN : Ideal.absNorm 𝔫.1 = pe * m)
    {k : ℤ} (hk : Odd k) {R : Type} [CommRing R]
    (φ : C_pkSpace p k 𝔫 R) (z : Gamma1CuspsUnram pe m) :
    C_pkSpace_equiv_gamma1CuspsUnram_pi hpe_pow hcop hpe hN hk R φ z =
      φ.1 (sl2zToAdelicGL z.rep) := rfl

end CuspLabelEquiv

end Lib.HilbertModularForms.Silliman.DegreeOne
