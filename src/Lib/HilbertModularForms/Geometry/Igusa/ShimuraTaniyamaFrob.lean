module

public import Lib.HilbertModularForms.Geometry.Igusa.CMGoodReduction
import Lib.HilbertModularForms.Geometry.Igusa.CMTorsionGenerator
import Lib.HilbertModularForms.Geometry.Igusa.FrobIdealSplitting
import Mathlib.Tactic.Lemma

/-!
# Shimura–Taniyama Frobenius Identity on `A_K[p^n]^{mult}`

Proves the Shimura–Taniyama Frobenius reciprocity identity (`DR80 L3137, L3250–3262`) for the
ordinary CM abelian torus `A_K`:
- On `A_K[p^n]^{mult} = ker(Frob_{q^b})`, Verschiebung `Ver_{q^b} = π` acts by multiplication by
  `-c ≡ u⁻¹ (mod p^n)`.
- On `A_K[p^n]^{ét} = ker(Ver_{q^b})`, Frobenius `Frob_{q^b} = star π` acts by `-c ≡ u⁻¹ (mod p^n)`.
- By Cartier duality (`Frob_{q^b} · Ver_{q^b} = q^b`), geometric Frobenius `Frob_{q^b}` acts on
  `Hom_{𝓞_F}(𝓞_F ⊗ μ_{p^n}, A_K[p^n]^{mult})` by multiplication by
  `π⁻¹ ≡ -c⁻¹ ≡ u (mod p^n)`.
-/

@[expose] public section

noncomputable section

open NumberField Ideal IsDedekindDomain NNReal
open scoped NumberField

namespace Lib.HilbertModularForms.Geometry.Igusa

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
variable {p r m n a : ℕ} {u : (𝓞 F ⧸ pPowIdeal F p n)ˣ}
variable {P : OrdinaryCMParams F p r m n a u} {v : Valuation ℂ NNReal} {hv : v p < 1}
  {cl : NarrowClassGroup F}

/-- The ring action of `𝓞 F` on `A_K = CMVec F ⧸ D.L` via `𝓞 F → 𝓞 K`. -/
def torusOFAction (D : CMPolarizationData P hv cl) (α : 𝓞 F) : D.Torus →+ D.Torus :=
  D.torusAction (algebraMap (𝓞 F) (𝓞 P.CMField) α)

private lemma torusAction_add (D : CMPolarizationData P hv cl) (x y : 𝓞 P.CMField) (t : D.Torus) :
    D.torusAction (x + y) t = D.torusAction x t + D.torusAction y t := by
  induction t using QuotientAddGroup.induction_on with
  | H z => change QuotientAddGroup.mk (cmAction P hv (x + y) z) = _; rw [map_add]; rfl

private lemma torusAction_mul (D : CMPolarizationData P hv cl) (x y : 𝓞 P.CMField) (t : D.Torus) :
    D.torusAction (x * y) t = D.torusAction x (D.torusAction y t) := by
  induction t using QuotientAddGroup.induction_on with
  | H z => change QuotientAddGroup.mk (cmAction P hv (x * y) z) = _; rw [map_mul]; rfl

private lemma torusAction_one (D : CMPolarizationData P hv cl) (t : D.Torus) :
    D.torusAction 1 t = t := by
  induction t using QuotientAddGroup.induction_on with
  | H z => change QuotientAddGroup.mk (cmAction P hv 1 z) = _; rw [map_one]; rfl

private lemma torusAction_nsmul (D : CMPolarizationData P hv cl) (k : ℕ) (t : D.Torus) :
    D.torusAction (k : 𝓞 P.CMField) t = k • t := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_smul]
    induction t using QuotientAddGroup.induction_on with
    | H z => change QuotientAddGroup.mk (cmAction P hv 0 z) = 0; rw [map_zero]; rfl
  | succ k ih => rw [Nat.cast_succ, torusAction_add, torusAction_one, ih, succ_nsmul]

private lemma torusOFAction_eq_self_of_mk_eq_one (D : CMPolarizationData P hv cl) {α : 𝓞 F}
    (hα : Ideal.Quotient.mk (pPowIdeal F p n) α = 1) {t : D.Torus} (ht : (p ^ n) • t = 0) :
    torusOFAction D α t = t := by
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (hα.trans (map_one _).symm))
  have hα_eq : α = 1 + k * (p : 𝓞 F) ^ n := by linear_combination hk
  rw [hα_eq, torusOFAction, map_add, torusAction_add, map_one, torusAction_one, map_mul,
    torusAction_mul, show algebraMap (𝓞 F) (𝓞 P.CMField) ((p : 𝓞 F) ^ n) = ((p ^ n : ℕ) : _)
      from by simp, torusAction_nsmul, ht, map_zero, add_zero]

private lemma torusOFAction_u_negC (D : CMPolarizationData P hv cl) :
    ∃ uLift : 𝓞 F, ∀ {t : D.Torus}, (p ^ n) • t = 0 →
      torusOFAction D uLift (torusOFAction D (-P.c) t) = t ∧
        torusOFAction D (-P.c) (torusOFAction D uLift t) = t := by
  obtain ⟨uLift, huLift⟩ := Ideal.Quotient.mk_surjective (u : 𝓞 F ⧸ pPowIdeal F p n)
  have hprod : Ideal.Quotient.mk (pPowIdeal F p n) (uLift * (-P.c)) = 1 := by
    rw [map_mul, map_neg, huLift, P.c_mod_pPow, neg_neg, Units.mul_inv]
  refine ⟨uLift, fun ht ↦ ⟨?_, ?_⟩⟩
  · rw [torusOFAction, torusOFAction, ← torusAction_mul, ← map_mul]
    exact torusOFAction_eq_self_of_mk_eq_one D hprod ht
  · rw [torusOFAction, torusOFAction, ← torusAction_mul, ← map_mul, mul_comm]
    exact torusOFAction_eq_self_of_mk_eq_one D hprod ht

private lemma torusAction_comm (D : CMPolarizationData P hv cl) (x y : 𝓞 P.CMField)
    (t : D.Torus) :
    D.torusAction x (D.torusAction y t) = D.torusAction y (D.torusAction x t) := by
  induction t using QuotientAddGroup.induction_on with
  | H z =>
    change QuotientAddGroup.mk (cmAction P hv x (cmAction P hv y z)) =
      QuotientAddGroup.mk (cmAction P hv y (cmAction P hv x z))
    have h1 : cmAction P hv x (cmAction P hv y z) = cmAction P hv (x * y) z := by
      rw [map_mul]; rfl
    have h2 : cmAction P hv y (cmAction P hv x z) = cmAction P hv (y * x) z := by
      rw [map_mul]; rfl
    rw [h1, h2, mul_comm]

/-- Verschiebung `π` restricted to `A_K[p^n]^{mult} = A_K[p^n] ∩ ker(star π)`. -/
def verOnMult (D : CMPolarizationData P hv cl) :
    multTorsionPart D n →+ multTorsionPart D n where
  toFun x := ⟨D.torusAction P.frobRootInt x.1, by
    refine ⟨?_, ?_⟩
    · change (p ^ n) • D.torusAction P.frobRootInt x.1 = 0
      rw [← map_nsmul]
      have hx : (p ^ n) • x.1 = 0 := x.2.1
      rw [hx, map_zero]
    · change D.torusAction (star P.frobRootInt) (D.torusAction P.frobRootInt x.1) = 0
      rw [torusAction_comm]
      have hx : D.torusAction (star P.frobRootInt) x.1 = 0 := x.2.2
      rw [hx, map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)

/-- Geometric Frobenius `star π` restricted to `A_K[p^n]^{ét} = A_K[p^n] ∩ ker(π)`. -/
def frobOnEtale (D : CMPolarizationData P hv cl) :
    etaleTorsionPart D n →+ etaleTorsionPart D n where
  toFun x := ⟨D.torusAction (star P.frobRootInt) x.1, by
    refine ⟨?_, ?_⟩
    · change (p ^ n) • D.torusAction (star P.frobRootInt) x.1 = 0
      rw [← map_nsmul]
      have hx : (p ^ n) • x.1 = 0 := x.2.1
      rw [hx, map_zero]
    · change D.torusAction P.frobRootInt (D.torusAction (star P.frobRootInt) x.1) = 0
      rw [torusAction_comm]
      have hx : D.torusAction P.frobRootInt x.1 = 0 := x.2.2
      rw [hx, map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)

/-- Action of `α ∈ 𝓞 F` restricted to `A_K[p^n]^{mult}`. -/
def ofActionOnMult (D : CMPolarizationData P hv cl) (α : 𝓞 F) :
    multTorsionPart D n →+ multTorsionPart D n where
  toFun x := ⟨torusOFAction D α x.1, by
    refine ⟨?_, ?_⟩
    · change (p ^ n) • torusOFAction D α x.1 = 0
      rw [← map_nsmul]
      have hx : (p ^ n) • x.1 = 0 := x.2.1
      rw [hx, map_zero]
    · change D.torusAction (star P.frobRootInt) (torusOFAction D α x.1) = 0
      rw [torusOFAction, torusAction_comm]
      have hx : D.torusAction (star P.frobRootInt) x.1 = 0 := x.2.2
      rw [hx, map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)

/-- Action of `α ∈ 𝓞 F` restricted to `A_K[p^n]^{ét}`. -/
def ofActionOnEtale (D : CMPolarizationData P hv cl) (α : 𝓞 F) :
    etaleTorsionPart D n →+ etaleTorsionPart D n where
  toFun x := ⟨torusOFAction D α x.1, by
    refine ⟨?_, ?_⟩
    · change (p ^ n) • torusOFAction D α x.1 = 0
      rw [← map_nsmul]
      have hx : (p ^ n) • x.1 = 0 := x.2.1
      rw [hx, map_zero]
    · change D.torusAction P.frobRootInt (torusOFAction D α x.1) = 0
      rw [torusOFAction, torusAction_comm]
      have hx : D.torusAction P.frobRootInt x.1 = 0 := x.2.2
      rw [hx, map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)

/-- The unit `-c mod p^n ∈ (𝓞 F / p^n 𝓞 F)ˣ`, equal to `u⁻¹`. -/
def negCUnit (P : OrdinaryCMParams F p r m n a u) : (𝓞 F ⧸ pPowIdeal F p n)ˣ :=
  Units.copy u⁻¹ (-Ideal.Quotient.mk (pPowIdeal F p n) P.c) (by rw [P.c_mod_pPow, neg_neg])
    (u : 𝓞 F ⧸ pPowIdeal F p n) (by simp)

/-- The Shimura–Taniyama geometric Frobenius monodromy eigenvalue `(-c)⁻¹ mod p^n`, equal to `u`. -/
def stFrobEigenvalue (P : OrdinaryCMParams F p r m n a u) : (𝓞 F ⧸ pPowIdeal F p n)ˣ :=
  (negCUnit P)⁻¹

/-- An `𝓞 F`-linear `μ_{p^n}`-Igusa trivialization `(𝓞 F / p^n 𝓞 F) ≃ A_K[p^n]^{mult}`. -/
structure IgusaTrivialization (D : CMPolarizationData P hv cl) where
  equiv : (𝓞 F ⧸ pPowIdeal F p n) ≃+ multTorsionPart D n
  map_ofAction : ∀ (α : 𝓞 F) (x : 𝓞 F ⧸ pPowIdeal F p n),
    equiv (Ideal.Quotient.mk (pPowIdeal F p n) α * x) = ofActionOnMult D α (equiv x)

/-- On `A_K[p^n]^{mult} = ker(star π)`, Verschiebung `π` acts as multiplication by `-c`. -/
theorem verOnMult_eq_neg_c (D : CMPolarizationData P hv cl) (x : multTorsionPart D n) :
    verOnMult D x = ofActionOnMult D (-P.c) x := by
  apply Subtype.ext
  change D.torusAction P.frobRootInt x.1 =
    D.torusAction (algebraMap (𝓞 F) (𝓞 P.CMField) (-P.c)) x.1
  rw [← frobRootInt_add_star, torusAction_add]
  have hx : D.torusAction (star P.frobRootInt) x.1 = 0 := x.2.2
  rw [hx, add_zero]

/-- On `A_K[p^n]^{ét} = ker(π)`, geometric Frobenius `star π` acts as multiplication by `-c`. -/
theorem frobOnEtale_eq_neg_c (D : CMPolarizationData P hv cl) (x : etaleTorsionPart D n) :
    frobOnEtale D x = ofActionOnEtale D (-P.c) x := by
  apply Subtype.ext
  change D.torusAction (star P.frobRootInt) x.1 =
    D.torusAction (algebraMap (𝓞 F) (𝓞 P.CMField) (-P.c)) x.1
  rw [← frobRootInt_add_star, torusAction_add]
  have hx : D.torusAction P.frobRootInt x.1 = 0 := x.2.2
  rw [hx, zero_add]

/-- Verschiebung `verOnMult D` is an automorphism of `A_K[p^n]^{mult}`. -/
theorem bijective_verOnMult (D : CMPolarizationData P hv cl) :
    Function.Bijective (verOnMult D) := by
  obtain ⟨uLift, hu⟩ := torusOFAction_u_negC D
  refine Function.bijective_iff_has_inverse.mpr ⟨(ofActionOnMult D uLift : _),
    fun x ↦ Subtype.ext (by rw [verOnMult_eq_neg_c]; exact (hu x.2.1).1),
    fun x ↦ Subtype.ext (by rw [verOnMult_eq_neg_c]; exact (hu x.2.1).2)⟩

/-- Geometric Frobenius `frobOnEtale D` is an automorphism of `A_K[p^n]^{ét}`. -/
theorem bijective_frobOnEtale (D : CMPolarizationData P hv cl) :
    Function.Bijective (frobOnEtale D) := by
  obtain ⟨uLift, hu⟩ := torusOFAction_u_negC D
  refine Function.bijective_iff_has_inverse.mpr ⟨(ofActionOnEtale D uLift : _),
    fun x ↦ Subtype.ext (by rw [frobOnEtale_eq_neg_c]; exact (hu x.2.1).1),
    fun x ↦ Subtype.ext (by rw [frobOnEtale_eq_neg_c]; exact (hu x.2.1).2)⟩

/-- The Shimura–Taniyama Frobenius eigenvalue `(-c)⁻¹ mod p^n` equals the target unit `u`. -/
theorem stFrobEigenvalue_eq_u (P : OrdinaryCMParams F p r m n a u) :
    stFrobEigenvalue P = u := by
  unfold stFrobEigenvalue negCUnit
  have h : Units.copy u⁻¹ (-Ideal.Quotient.mk (pPowIdeal F p n) P.c)
      (by rw [P.c_mod_pPow, neg_neg]) (u : 𝓞 F ⧸ pPowIdeal F p n) (by simp) = u⁻¹ := by
    ext; simp [P.c_mod_pPow]
  rw [h, inv_inv]

/-- `A_K[p^n]^{mult}` is free of rank `1` over `𝓞 F / p^n 𝓞 F`. -/
theorem exists_igusaTrivialization (D : CMPolarizationData P hv cl) :
    Nonempty (IgusaTrivialization D) := by
  obtain ⟨g₀, hg₀_surj, hg₀_ker⟩ := exists_torsion_gen D
  obtain ⟨hsup, hmul, hker_star, _, hmem2, hsurj2⟩ := frob_ideal_properties P
  obtain ⟨π₀, hπ₀, π₁, hπ₁, hπ01⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hsup)
  have hg_mem : D.torusAction π₀ g₀.1 ∈ multTorsionPart D n := by
    refine ⟨?_, ?_⟩
    · change (p ^ n) • D.torusAction π₀ g₀.1 = 0
      have hg₀_tor : (p ^ n) • g₀.1 = 0 := g₀.2
      rw [← map_nsmul, hg₀_tor, map_zero]
    · change D.torusAction (star P.frobRootInt) (D.torusAction π₀ g₀.1) = 0
      rw [← torusAction_mul, mul_comm]
      exact (hg₀_ker _).mpr (hmul (Ideal.mul_mem_mul hπ₀ (Ideal.subset_span (by simp))))
  let g : multTorsionPart D n := ⟨D.torusAction π₀ g₀.1, hg_mem⟩
  let Φ : 𝓞 F →+ multTorsionPart D n :=
    { toFun := fun α ↦ ofActionOnMult D α g
      map_zero' := Subtype.ext (by
        change D.torusAction (algebraMap (𝓞 F) (𝓞 P.CMField) 0) g.1 = 0
        rw [map_zero]; simpa using torusAction_nsmul D 0 g.1)
      map_add' := fun α β ↦ Subtype.ext (by
        change D.torusAction (algebraMap (𝓞 F) (𝓞 P.CMField) (α + β)) g.1 =
          D.torusAction _ g.1 + D.torusAction _ g.1
        rw [map_add, torusAction_add]) }
  have hΦ_surj : Function.Surjective Φ := by
    intro t
    obtain ⟨x, hx⟩ := hg₀_surj ⟨t.1, t.2.1⟩
    have hx_ker : star P.frobRootInt * x ∈ Ideal.span {(p : 𝓞 P.CMField) ^ n} := by
      rw [← hg₀_ker, torusAction_mul, hx]; exact t.2.2
    have hx_I1 : x ∈ Ideal.span {(p : 𝓞 P.CMField) ^ n, P.frobRootInt} := hker_star x hx_ker
    obtain ⟨α, hα⟩ := hsurj2 x
    refine ⟨α, Subtype.ext ?_⟩
    change D.torusAction (algebraMap (𝓞 F) (𝓞 P.CMField) α) (D.torusAction π₀ g₀.1) = t.1
    rw [← torusAction_mul, ← hx]
    have hdiff : x - algebraMap (𝓞 F) (𝓞 P.CMField) α * π₀ ∈ Ideal.span {(p : 𝓞 P.CMField) ^ n} := by
      have hid : x - algebraMap (𝓞 F) (𝓞 P.CMField) α * π₀ =
          x * π₁ + (x - algebraMap (𝓞 F) (𝓞 P.CMField) α) * π₀ := by
        calc x - algebraMap (𝓞 F) (𝓞 P.CMField) α * π₀
            = x * (π₀ + π₁) - algebraMap (𝓞 F) (𝓞 P.CMField) α * π₀ := by rw [hπ01, mul_one]
          _ = x * π₁ + (x - algebraMap (𝓞 F) (𝓞 P.CMField) α) * π₀ := by ring
      rw [hid]
      exact Ideal.add_mem _ (hmul (Ideal.mul_mem_mul hx_I1 hπ₁))
        (by rw [mul_comm]; exact hmul (Ideal.mul_mem_mul hπ₀ hα))
    have h0 := (hg₀_ker _).mpr hdiff
    rw [show x = algebraMap (𝓞 F) (𝓞 P.CMField) α * π₀ +
        (x - algebraMap (𝓞 F) (𝓞 P.CMField) α * π₀) from by ring, torusAction_add, h0, add_zero]
  have hΦ_ker : Φ.ker = (pPowIdeal F p n).toAddSubgroup := by
    ext α
    simp only [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, Φ, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, Subtype.ext_iff, ZeroMemClass.coe_zero]
    change D.torusAction (algebraMap (𝓞 F) (𝓞 P.CMField) α) (D.torusAction π₀ g₀.1) = 0 ↔
      α ∈ pPowIdeal F p n
    rw [← torusAction_mul, hg₀_ker]
    refine ⟨fun hmem ↦ hmem2 α ?_, fun hmem ↦ ?_⟩
    · have hid : algebraMap (𝓞 F) (𝓞 P.CMField) α =
          algebraMap (𝓞 F) (𝓞 P.CMField) α * π₀ + algebraMap (𝓞 F) (𝓞 P.CMField) α * π₁ := by
        calc algebraMap (𝓞 F) (𝓞 P.CMField) α
            = algebraMap (𝓞 F) (𝓞 P.CMField) α * (π₀ + π₁) := by rw [hπ01, mul_one]
          _ = _ := by ring
      have hJ2 : Ideal.span {(p : 𝓞 P.CMField) ^ n} ≤
          Ideal.span {(p : 𝓞 P.CMField) ^ n, star P.frobRootInt} :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (by simp)))
      rw [hid]
      exact Ideal.add_mem _ (hJ2 hmem) (Ideal.mul_mem_left _ _ hπ₁)
    · obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hmem
      rw [map_mul, map_pow, map_natCast, mul_comm ((p : 𝓞 P.CMField) ^ n), mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  have hres : ∃ equiv : (𝓞 F ⧸ (pPowIdeal F p n).toAddSubgroup) ≃+ multTorsionPart D n,
      ∀ α : 𝓞 F, equiv (QuotientAddGroup.mk α) = Φ α := by
    have hq : ∃ equiv : (𝓞 F ⧸ Φ.ker) ≃+ multTorsionPart D n,
        ∀ α : 𝓞 F, equiv (QuotientAddGroup.mk α) = Φ α :=
      ⟨QuotientAddGroup.quotientKerEquivOfSurjective Φ hΦ_surj, fun α ↦ rfl⟩
    rwa [hΦ_ker] at hq
  obtain ⟨equiv, hequiv⟩ := hres
  refine ⟨⟨equiv, fun α y ↦ ?_⟩⟩
  obtain ⟨β, rfl⟩ := Ideal.Quotient.mk_surjective y
  change equiv (QuotientAddGroup.mk (α * β)) = ofActionOnMult D α (equiv (QuotientAddGroup.mk β))
  rw [hequiv, hequiv]
  apply Subtype.ext
  change D.torusAction (algebraMap (𝓞 F) (𝓞 P.CMField) (α * β)) g.1 =
    D.torusAction (algebraMap (𝓞 F) (𝓞 P.CMField) α)
      (D.torusAction (algebraMap (𝓞 F) (𝓞 P.CMField) β) g.1)
  rw [map_mul, torusAction_mul]

/-- **Shimura–Taniyama Frobenius identity on `A_K[p^n]^{mult}`:**
Under any `𝓞 F`-linear trivialization `ι : (𝓞 F / p^n) ≃ A_K[p^n]^{mult}`, Verschiebung acts
by `u⁻¹`, i.e., `verOnMult D (ι (u · x)) = ι x`, so geometric Frobenius `Frob_{q^b} = Ver_{q^b}⁻¹`
acts on `Hom_{𝓞_F}(𝓞_F ⊗ μ_{p^n}, A_K[p^n]^{mult})` by multiplication by `u`. -/
theorem shimuraTaniyama_frob_identity (D : CMPolarizationData P hv cl)
    (ι : IgusaTrivialization D) (x : 𝓞 F ⧸ pPowIdeal F p n) :
    verOnMult D (ι.equiv ((u : 𝓞 F ⧸ pPowIdeal F p n) * x)) = ι.equiv x := by
  obtain ⟨uLift, huLift⟩ := Ideal.Quotient.mk_surjective (u : 𝓞 F ⧸ pPowIdeal F p n)
  have hprod : Ideal.Quotient.mk (pPowIdeal F p n) (-P.c * uLift) = 1 := by
    rw [map_mul, map_neg, huLift, P.c_mod_pPow, neg_neg, Units.inv_mul]
  rw [← huLift, ι.map_ofAction, verOnMult_eq_neg_c]
  apply Subtype.ext
  change torusOFAction D (-P.c) (torusOFAction D uLift (ι.equiv x).1) = (ι.equiv x).1
  rw [torusOFAction, torusOFAction, ← torusAction_mul, ← map_mul]
  exact torusOFAction_eq_self_of_mk_eq_one D hprod (ι.equiv x).2.1

/-- Local `𝔭`-adic Shimura–Taniyama congruence: for every `𝔭 ∣ p`, the Hensel unit root `α`
of `X^2 + c X + q^b` in `𝔭.adicCompletionIntegers F` satisfies `u · α ≡ 1 (mod p^n)`. -/
theorem shimuraTaniyama_local_congruence (P : OrdinaryCMParams F p r m n a u)
    (𝔭 : HeightOneSpectrum (𝓞 F)) (h𝔭 : (p : 𝓞 F) ∈ 𝔭.asIdeal)
    (α : 𝔭.adicCompletionIntegers F)
    (hroot : (P.weilPolyInt.map (algebraMap (𝓞 F) (𝔭.adicCompletionIntegers F))).IsRoot α)
    (hunit : IsUnit α) :
    ∀ uLift : 𝓞 F, Ideal.Quotient.mk (pPowIdeal F p n) uLift = (u : 𝓞 F ⧸ pPowIdeal F p n) →
      algebraMap (𝓞 F) (𝔭.adicCompletionIntegers F) uLift * α - 1 ∈
        Ideal.map (algebraMap (𝓞 F) (𝔭.adicCompletionIntegers F)) (pPowIdeal F p n) := by
  intro uLift huLift
  let _ := h𝔭
  set f := algebraMap (𝓞 F) (𝔭.adicCompletionIntegers F)
  have hroot' : α ^ 2 + f P.c * α + f (P.qPow : 𝓞 F) = 0 := by
    simpa [OrdinaryCMParams.weilPolyInt, Polynomial.IsRoot, Polynomial.eval_map] using hroot
  have hq_mem : (P.qPow : 𝓞 F) ∈ pPowIdeal F p n := by
    rw [Ideal.mem_span_singleton, OrdinaryCMParams.qPow]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le P.hn_le_rb
    refine ⟨(p : 𝓞 F) ^ k, ?_⟩
    rw [hk, pow_add]; push_cast; ring
  have hq_map : f (P.qPow : 𝓞 F) ∈ Ideal.map f (pPowIdeal F p n) :=
    Ideal.mem_map_of_mem f hq_mem
  obtain ⟨αinv, hαinv⟩ := hunit
  have hα_c : α + f P.c = -((αinv⁻¹ : (𝔭.adicCompletionIntegers F)ˣ) :
      𝔭.adicCompletionIntegers F) * f (P.qPow : 𝓞 F) := by
    have hmul : α * (α + f P.c) = -f (P.qPow : 𝓞 F) := by linear_combination hroot'
    have h1 := congrArg (((αinv⁻¹ : (𝔭.adicCompletionIntegers F)ˣ) :
      𝔭.adicCompletionIntegers F) * ·) hmul
    rw [← mul_assoc, ← hαinv, Units.inv_mul, one_mul] at h1
    rw [hαinv] at h1
    linear_combination h1
  have hα_c_mem : α + f P.c ∈ Ideal.map f (pPowIdeal F p n) := by
    rw [hα_c, neg_mul]
    exact neg_mem (Ideal.mul_mem_left _ _ hq_map)
  have huc_zero : Ideal.Quotient.mk (pPowIdeal F p n) (uLift * P.c + 1) = 0 := by
    rw [map_add, map_mul, map_one, huLift, P.c_mod_pPow, mul_neg, Units.mul_inv, neg_add_cancel]
  have huc_map : f uLift * f P.c + 1 ∈ Ideal.map f (pPowIdeal F p n) := by
    have := Ideal.mem_map_of_mem f (Ideal.Quotient.eq_zero_iff_mem.mp huc_zero)
    simpa [map_add, map_mul, map_one] using this
  have hid : f uLift * α - 1 = f uLift * (α + f P.c) - (f uLift * f P.c + 1) := by ring
  rw [hid]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hα_c_mem) huc_map

end Lib.HilbertModularForms.Geometry.Igusa
