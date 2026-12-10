module

public import Lib.General.NumberTheory.CMFields
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Explicit Ordinary CM Fields for Deligne–Ribet Igusa Irreducibility

Given totally real `F`, prime `p` (incl. `p = 2`, `p ∣ d_F`), odd `m` coprime to `2p`, `n ≥ 1`,
`r ≥ 1` (`q = p^r`), `a ≥ 1`, and `u ∈ (𝓞_F / p^n 𝓞_F)ˣ`, constructs Deligne–Ribet parameters
`(c, b)` (`DR80 L3218–3262`) and the ordinary CM extension `K = F[x]/(x^2 + c x + q^b)`.
-/

@[expose] public section

noncomputable section

open NumberField Polynomial Ideal IsDedekindDomain
open scoped NumberField

namespace Lib.HilbertModularForms.Geometry.Igusa

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

/-- The principal ideal `(p^n)` in `𝓞 F`. -/
abbrev pPowIdeal (F : Type) [Field F] [NumberField F] (p n : ℕ) : Ideal (𝓞 F) :=
  Ideal.span {((p : 𝓞 F) ^ n)}

/-- The principal ideal `(m^2)` in `𝓞 F`. -/
abbrev levelSqIdeal (F : Type) [Field F] [NumberField F] (m : ℕ) : Ideal (𝓞 F) :=
  Ideal.span {((m : 𝓞 F) ^ 2)}

/-- Explicit Deligne–Ribet parameters `(c, b)` (`DR80 L3218–3262`) producing an ordinary CM
extension `K = F[x]/(x^2 + c x + p^{r b})` with unit residue `u ∈ (𝓞_F / p^n 𝓞_F)ˣ`,
rational `m`-torsion, and `c` a unit mod `2` (so `∃ β ∈ 𝓞_K, star β = 1 - β`). -/
structure OrdinaryCMParams (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
    (p r m n a : ℕ) (u : (𝓞 F ⧸ pPowIdeal F p n)ˣ) where
  c : 𝓞 F
  b : ℕ
  hp : p.Prime
  hr : 0 < r
  hm : 0 < m
  hm_coprime : Nat.Coprime m (2 * p)
  hn : 1 ≤ n
  ha : 0 < a
  hb : 0 < b
  ha_dvd_b : a ∣ b
  qPow_mod_mSq : p ^ (r * b) ≡ 1 [MOD m ^ 2]
  hn_le_rb : n ≤ r * b
  c_mod_mSq : Ideal.Quotient.mk (levelSqIdeal F m) c = -2
  c_mod_pPow : Ideal.Quotient.mk (pPowIdeal F p n) c = -((u⁻¹ : (𝓞 F ⧸ pPowIdeal F p n)ˣ) : _)
  c_unit_mod_two : IsUnit (Ideal.Quotient.mk (Ideal.span {(2 : 𝓞 F)}) c)
  disc_neg : ∀ w : InfinitePlace F, ((w.embedding (c : F)).re) ^ 2 < 4 * ((p ^ (r * b) : ℕ) : ℝ)

variable {p r m n a : ℕ} {u : (𝓞 F ⧸ pPowIdeal F p n)ˣ}

/-- The prime-power `q^b = p^{r * b}`. -/
def OrdinaryCMParams.qPow (P : OrdinaryCMParams F p r m n a u) : ℕ :=
  p ^ (r * P.b)

/-- The integral Weil polynomial `X^2 + c X + q^b ∈ (𝓞 F)[X]`. -/
def OrdinaryCMParams.weilPolyInt (P : OrdinaryCMParams F p r m n a u) : Polynomial (𝓞 F) :=
  X ^ 2 + C P.c * X + C (P.qPow : 𝓞 F)

/-- The Weil polynomial `X^2 + c X + q^b ∈ F[X]`. -/
def OrdinaryCMParams.weilPoly (P : OrdinaryCMParams F p r m n a u) : Polynomial F :=
  X ^ 2 + C (P.c : F) * X + C (P.qPow : F)

private lemma no_real_root (P : OrdinaryCMParams F p r m n a u) (w : InfinitePlace F)
    {φ : F →+* ℂ} (hφ : ComplexEmbedding.IsReal φ) (hnorm : ‖φ (P.c : F)‖ = w (P.c : F))
    (x : ℝ) (hx : (x : ℂ) ^ 2 + φ (P.c : F) * x + (P.qPow : ℂ) = 0) : False := by
  have hre : ∀ {g : F →+* ℂ}, ComplexEmbedding.IsReal g → ∀ z, g z = ((g z).re : ℂ) := fun hg z ↦
    (Complex.conj_eq_iff_re.mp (by
      simpa [ComplexEmbedding.conjugate] using DFunLike.congr_fun (ComplexEmbedding.isReal_iff.mp hg) z)).symm
  have hcr := hre hφ (P.c : F); have hwr := hre (IsTotallyReal.complexEmbedding_isReal w.embedding) (P.c : F)
  rw [← InfinitePlace.norm_embedding_eq, hcr, hwr, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs] at hnorm
  have hsq := congrArg (· ^ 2) hnorm; simp only [sq_abs] at hsq
  have h0 := congrArg Complex.re hx; rw [hcr] at h0
  simp only [Complex.add_re, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
    Complex.natCast_re, Complex.zero_re] at h0
  have h1 : (2 * x + (φ (P.c : F)).re) ^ 2 = ((φ (P.c : F)).re) ^ 2 - 4 * (P.qPow : ℝ) := by linarith
  have h2 : ((w.embedding (P.c : F)).re) ^ 2 < 4 * (P.qPow : ℝ) := P.disc_neg w
  linarith [sq_nonneg (2 * x + (φ (P.c : F)).re)]

private lemma monic_quad {R : Type*} [CommRing R] [Nontrivial R] (a b : R) :
    (X ^ 2 + C a * X + C b).Monic := by
  rw [add_assoc]
  refine monic_X_pow_add ((degree_add_le _ _).trans_lt (max_lt ?_ (degree_C_le.trans_lt (by simp))))
  exact ((degree_mul_le _ _).trans (add_le_add degree_C_le (by rw [degree_X]))).trans_lt (by decide)

private lemma weilPoly_natDegree (P : OrdinaryCMParams F p r m n a u) : P.weilPoly.natDegree = 2 := by
  have hlt : (C (P.c : F) * X + C (P.qPow : F)).natDegree < (X ^ 2 : F[X]).natDegree := by
    have : (C (P.c : F) * X + C (P.qPow : F)).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp)) (by simp))
    simpa using Nat.lt_succ_of_le this
  rw [OrdinaryCMParams.weilPoly, add_assoc, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

/-- Existence of Deligne–Ribet ordinary CM parameters for any prime `p`, odd `m` coprime to `2p`,
`n ≥ 1`, `r ≥ 1`, `a ≥ 1`, and any unit `u ∈ (𝓞_F / p^n 𝓞_F)ˣ`. -/
theorem exists_ordinaryCMParams (hp : p.Prime) (hr : 0 < r) (hm : 0 < m)
    (hm_coprime : Nat.Coprime m (2 * p)) (hn : 1 ≤ n) (ha : 0 < a)
    (u : (𝓞 F ⧸ pPowIdeal F p n)ˣ) :
    Nonempty (OrdinaryCMParams F p r m n a u) := by
  have hmp : Nat.Coprime m p := hm_coprime.coprime_dvd_right (dvd_mul_left p 2)
  have hm2 : Nat.Coprime m 2 := hm_coprime.coprime_dvd_right (dvd_mul_right 2 p)
  have cast_cop : ∀ {x y : ℕ}, Nat.Coprime x y → IsCoprime (x : 𝓞 F) (y : 𝓞 F) := fun h ↦ by
    simpa using (Nat.isCoprime_iff_coprime.mpr h).map (Int.castRingHom (𝓞 F))
  have hc_ex : ∃ c : 𝓞 F, Ideal.Quotient.mk (levelSqIdeal F m) c = -2 ∧
      Ideal.Quotient.mk (pPowIdeal F p n) c = -((u⁻¹ : (𝓞 F ⧸ pPowIdeal F p n)ˣ) : _) ∧
      IsUnit (Ideal.Quotient.mk (Ideal.span {(2 : 𝓞 F)}) c) := by
    by_cases hp2 : p = 2
    · have hcop : IsCoprime (levelSqIdeal F m) (pPowIdeal F p n) :=
        (Ideal.isCoprime_span_singleton_iff _ _).mpr (by simpa using (cast_cop hmp).pow)
      obtain ⟨c, hc⟩ := (Ideal.quotientInfEquivQuotientProd _ _ hcop).surjective (-2, -((u⁻¹ : _) : _))
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      have h1 : Ideal.Quotient.mk (levelSqIdeal F m) c = -2 := (Prod.ext_iff.mp hc).1
      have h2 : Ideal.Quotient.mk (pPowIdeal F p n) c = -((u⁻¹ : (𝓞 F ⧸ pPowIdeal F p n)ˣ) : _) :=
        (Prod.ext_iff.mp hc).2
      have hle : pPowIdeal F p n ≤ Ideal.span {(2 : 𝓞 F)} := by
        rw [pPowIdeal, hp2, Ideal.span_singleton_le_span_singleton]; simpa using dvd_pow_self (2 : 𝓞 F) (by omega)
      exact ⟨c, h1, h2, by rw [← Ideal.Quotient.factor_mk hle, h2]; exact ((-u⁻¹).isUnit).map _⟩
    · have hp_odd : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr
        fun h ↦ hp2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)
      have hcop1 : IsCoprime (pPowIdeal F p n) (Ideal.span {(2 : 𝓞 F)}) :=
        (Ideal.isCoprime_span_singleton_iff _ _).mpr (by simpa using (cast_cop hp_odd).pow_left)
      obtain ⟨c₁, hc₁⟩ := (Ideal.quotientInfEquivQuotientProd _ _ hcop1).surjective (-((u⁻¹ : _) : _), 1)
      obtain ⟨c₁, rfl⟩ := Ideal.Quotient.mk_surjective c₁
      have hc₁p : Ideal.Quotient.mk (pPowIdeal F p n) c₁ = -((u⁻¹ : (𝓞 F ⧸ pPowIdeal F p n)ˣ) : _) :=
        (Prod.ext_iff.mp hc₁).1
      have hc₁2 : Ideal.Quotient.mk (Ideal.span {(2 : 𝓞 F)}) c₁ = 1 := (Prod.ext_iff.mp hc₁).2
      let J : Ideal (𝓞 F) := Ideal.span {((p : 𝓞 F) ^ n * 2)}
      have hcop2 : IsCoprime (levelSqIdeal F m) J := (Ideal.isCoprime_span_singleton_iff _ _).mpr <| by
        simpa [J] using (cast_cop ((hmp.pow 2 n).mul_right (hm2.pow_left 2)))
      obtain ⟨c, hc⟩ := (Ideal.quotientInfEquivQuotientProd _ _ hcop2).surjective (-2, Ideal.Quotient.mk J c₁)
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      have hJm : Ideal.Quotient.mk (levelSqIdeal F m) c = -2 := (Prod.ext_iff.mp hc).1
      have hJJ : Ideal.Quotient.mk J c = Ideal.Quotient.mk J c₁ := (Prod.ext_iff.mp hc).2
      have hJp : J ≤ pPowIdeal F p n := Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right _ _)
      have hJ2 : J ≤ Ideal.span {(2 : 𝓞 F)} := Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_left _ _)
      exact ⟨c, hJm, by rw [← Ideal.Quotient.factor_mk hJp, hJJ, Ideal.Quotient.factor_mk hJp, hc₁p],
        by rw [← Ideal.Quotient.factor_mk hJ2, hJJ, Ideal.Quotient.factor_mk hJ2, hc₁2]; exact isUnit_one⟩
  obtain ⟨c, hc_m, hc_p, hc_2⟩ := hc_ex
  let B : ℕ := Finset.univ.sup fun w : InfinitePlace F ↦ ⌈(w.embedding (c : F)).re ^ 2⌉₊
  let k : ℕ := max n B + 1; let b : ℕ := k * a * (m ^ 2).totient
  have hk_rb : k ≤ r * b := by
    have : 1 ≤ r * (a * (m ^ 2).totient) := Nat.mul_pos hr (Nat.mul_pos ha (Nat.totient_pos.mpr (by positivity)))
    simpa [b, mul_assoc, mul_left_comm] using Nat.mul_le_mul_left k this
  refine ⟨⟨c, b, hp, hr, hm, hm_coprime, hn, ha,
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) ha) (Nat.totient_pos.mpr (by positivity)),
    ⟨k * (m ^ 2).totient, by ring⟩, ?_,
    le_trans (le_trans (le_max_left n B) (Nat.le_succ _)) hk_rb, hc_m, hc_p, hc_2, fun w ↦ ?_⟩⟩
  · have hmod := (Nat.ModEq.pow_totient (hmp.symm.pow_right 2)).pow (r * k * a)
    rw [← pow_mul, one_pow] at hmod; simpa [b, mul_assoc, mul_left_comm, mul_comm] using hmod
  · have hB : ((w.embedding (c : F)).re) ^ 2 ≤ (B : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
      (Finset.le_sup (f := fun w : InfinitePlace F ↦ ⌈(w.embedding (c : F)).re ^ 2⌉₊) (Finset.mem_univ w)))
    have hpow : B < p ^ (r * b) :=
      lt_of_lt_of_le (lt_trans (Nat.lt_succ_of_le (le_max_right n B)) Nat.lt_two_pow_self)
        ((Nat.pow_le_pow_left hp.two_le k).trans (Nat.pow_le_pow_right hp.pos hk_rb))
    have : (B : ℝ) < ((p ^ (r * b) : ℕ) : ℝ) := by exact_mod_cast hpow
    linarith [show (0 : ℝ) ≤ ((p ^ (r * b) : ℕ) : ℝ) from Nat.cast_nonneg _]

/-- The Weil polynomial `X^2 + c X + q^b` is irreducible over `F`. -/
theorem OrdinaryCMParams.irreducible_weilPoly (P : OrdinaryCMParams F p r m n a u) :
    Irreducible P.weilPoly := by
  have hdeg := weilPoly_natDegree P
  have hno_root : ∀ x : F, ¬ P.weilPoly.IsRoot x := fun x hx ↦ by
    let w : InfinitePlace F := Classical.arbitrary _
    have hre : w.embedding x = ((w.embedding x).re : ℂ) := (Complex.conj_eq_iff_re.mp (by
      simpa [ComplexEmbedding.conjugate] using DFunLike.congr_fun
        (ComplexEmbedding.isReal_iff.mp (IsTotallyReal.complexEmbedding_isReal w.embedding)) x)).symm
    rw [IsRoot.def, weilPoly, eval_add, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_C] at hx
    have h0 := congrArg w.embedding hx
    simp only [map_add, map_mul, map_pow, map_natCast, map_zero] at h0; rw [hre] at h0
    exact no_real_root P w (IsTotallyReal.complexEmbedding_isReal _)
      (InfinitePlace.norm_embedding_eq _ _) (w.embedding x).re h0
  rw [irreducible_iff]
  refine ⟨fun h ↦ by have := natDegree_eq_zero_of_isUnit h; omega, fun {f g} hfg ↦ ?_⟩
  have hp0 : P.weilPoly ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hdeg; cases hdeg
  have hf0 : f ≠ 0 := left_ne_zero_of_mul (hfg ▸ hp0); have hg0 : g ≠ 0 := right_ne_zero_of_mul (hfg ▸ hp0)
  have hsum := natDegree_mul hf0 hg0; rw [← hfg, hdeg] at hsum
  have unit_deg0 : ∀ {q : F[X]}, q ≠ 0 → q.natDegree = 0 → IsUnit q := fun hq0 hqd ↦ by
    rw [eq_C_of_natDegree_eq_zero hqd]
    exact isUnit_C.mpr (Ne.isUnit fun h0 ↦ hq0 (by rw [eq_C_of_natDegree_eq_zero hqd, h0, C_0]))
  rcases Nat.eq_zero_or_pos f.natDegree with hf | hf; · exact Or.inl (unit_deg0 hf0 hf)
  rcases Nat.eq_zero_or_pos g.natDegree with hg | hg; · exact Or.inr (unit_deg0 hg0 hg)
  have hf1 : f.natDegree = 1 := by omega
  have hlc : f.coeff 1 ≠ 0 := by have hne := Polynomial.leadingCoeff_ne_zero.mpr hf0; rwa [Polynomial.leadingCoeff, hf1] at hne
  have hrt : f.IsRoot (-f.coeff 0 / f.coeff 1) := by
    rw [IsRoot.def, eq_X_add_C_of_natDegree_le_one hf1.le]; simp; field_simp; ring
  exact absurd (by rw [IsRoot.def, hfg, eval_mul, hrt, zero_mul]) (hno_root _)

instance OrdinaryCMParams.fact_irreducible_weilPoly (P : OrdinaryCMParams F p r m n a u) :
    Fact (Irreducible P.weilPoly) :=
  ⟨P.irreducible_weilPoly⟩

/-- The quadratic CM field `K = F[X] / (X^2 + c X + q^b)`. -/
abbrev OrdinaryCMParams.CMField (P : OrdinaryCMParams F p r m n a u) : Type :=
  AdjoinRoot P.weilPoly

/-- The distinguished root `π` of `X^2 + c X + q^b` in `K`. -/
def OrdinaryCMParams.frobRoot (P : OrdinaryCMParams F p r m n a u) : P.CMField :=
  AdjoinRoot.root P.weilPoly

/-- The algebraic equation `π^2 + c π + q^b = 0` in `K`. -/
lemma OrdinaryCMParams.frobRoot_sq_add (P : OrdinaryCMParams F p r m n a u) :
    P.frobRoot ^ 2 + AdjoinRoot.of P.weilPoly (P.c : F) * P.frobRoot +
      AdjoinRoot.of P.weilPoly (P.qPow : F) = 0 := by
  have h := AdjoinRoot.eval₂_root P.weilPoly
  rw [weilPoly, eval₂_add, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_C] at h
  exact h

/-- Complex conjugation on `K = F[X]/(X^2 + c X + q^b)`, sending `π ↦ -c - π`. -/
def OrdinaryCMParams.conjHom (P : OrdinaryCMParams F p r m n a u) : P.CMField →ₐ[F] P.CMField :=
  AdjoinRoot.liftAlgHom P.weilPoly (Algebra.ofId F P.CMField)
    (-AdjoinRoot.of P.weilPoly (P.c : F) - P.frobRoot) (by
      have h := P.frobRoot_sq_add
      change aeval (-AdjoinRoot.of P.weilPoly (P.c : F) - P.frobRoot)
        (X ^ 2 + C (P.c : F) * X + C (P.qPow : F)) = 0
      rw [map_add, map_add, map_mul, map_pow, aeval_X, aeval_C, aeval_C]
      change (-AdjoinRoot.of P.weilPoly (P.c : F) - P.frobRoot) ^ 2 +
        AdjoinRoot.of P.weilPoly (P.c : F) *
          (-AdjoinRoot.of P.weilPoly (P.c : F) - P.frobRoot) +
        AdjoinRoot.of P.weilPoly (P.qPow : F) = 0
      linear_combination h)

/-- `conjHom` is an involution on `K`. -/
lemma OrdinaryCMParams.conjHom_comp_self (P : OrdinaryCMParams F p r m n a u) (x : P.CMField) :
    P.conjHom (P.conjHom x) = x := by
  induction x using AdjoinRoot.induction_on with
  | ih q =>
    have h1 : P.conjHom (AdjoinRoot.mk P.weilPoly q) =
        aeval (-AdjoinRoot.of P.weilPoly (P.c : F) - P.frobRoot) q :=
      AdjoinRoot.liftAlgHom_mk ..
    have h2 : P.conjHom P.frobRoot = -AdjoinRoot.of P.weilPoly (P.c : F) - P.frobRoot :=
      AdjoinRoot.liftAlgHom_root ..
    have h3 : P.conjHom (-AdjoinRoot.of P.weilPoly (P.c : F) - P.frobRoot) = P.frobRoot := by
      have hc : P.conjHom (AdjoinRoot.of P.weilPoly (P.c : F)) =
          AdjoinRoot.of P.weilPoly (P.c : F) := P.conjHom.commutes (P.c : F)
      rw [map_sub, map_neg, h2, hc]
      ring
    rw [h1, ← Polynomial.aeval_algHom_apply, h3]
    exact AdjoinRoot.aeval_eq q

instance OrdinaryCMParams.instStarRingCMField (P : OrdinaryCMParams F p r m n a u) :
    StarRing P.CMField where
  star := P.conjHom
  star_involutive := P.conjHom_comp_self
  star_mul x y := by rw [map_mul, mul_comm]
  star_add x y := map_add P.conjHom x y

instance OrdinaryCMParams.instStarRingRingOfIntegers (P : OrdinaryCMParams F p r m n a u) :
    StarRing (𝓞 P.CMField) where
  star x := ⟨P.conjHom x.1, x.2.map P.conjHom.toRingHom.toIntAlgHom⟩
  star_involutive x := Subtype.ext (P.conjHom_comp_self x.1)
  star_mul x y := Subtype.ext (by
    change P.conjHom (x.1 * y.1) = P.conjHom y.1 * P.conjHom x.1
    rw [map_mul, mul_comm])
  star_add x y := Subtype.ext (map_add P.conjHom x.1 y.1)

/-- `K` is totally complex since `c^2 - 4 q^b ≪ 0`. -/
theorem OrdinaryCMParams.isTotallyComplex_cmField (P : OrdinaryCMParams F p r m n a u) :
    IsTotallyComplex P.CMField := by
  refine ⟨fun v ↦ InfinitePlace.not_isReal_iff_isComplex.mp fun hv ↦ ?_⟩
  let φ := v.embedding; let ψ := φ.comp (AdjoinRoot.of P.weilPoly)
  have hφ : φ P.frobRoot = ((φ P.frobRoot).re : ℂ) := (Complex.conj_eq_iff_re.mp (by
    simpa [ComplexEmbedding.conjugate] using
      DFunLike.congr_fun (ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hv)) _)).symm
  have h0 := congrArg φ P.frobRoot_sq_add
  simp only [map_add, map_mul, map_pow, map_natCast, map_zero] at h0
  change (φ P.frobRoot) ^ 2 + ψ (P.c : F) * φ P.frobRoot + (P.qPow : ℂ) = 0 at h0
  rw [hφ] at h0
  exact no_real_root P (InfinitePlace.mk ψ) (IsTotallyReal.complexEmbedding_isReal ψ) rfl _ h0

/-- `K` is a CM number field. -/
theorem OrdinaryCMParams.isCMField_cmField (P : OrdinaryCMParams F p r m n a u) :
    IsCMField P.CMField := by
  have : IsTotallyComplex P.CMField := P.isTotallyComplex_cmField
  have : Algebra.IsQuadraticExtension F P.CMField :=
    ⟨by rw [(AdjoinRoot.powerBasis P.irreducible_weilPoly.ne_zero).finrank]; exact weilPoly_natDegree P⟩
  exact IsCMField.ofCMExtension F P.CMField

/-- `π` is an algebraic integer in `K`. -/
theorem OrdinaryCMParams.isIntegral_frobRoot (P : OrdinaryCMParams F p r m n a u) :
    IsIntegral ℤ P.frobRoot := by
  refine isIntegral_trans P.frobRoot ⟨P.weilPolyInt, monic_quad _ _, ?_⟩
  rw [weilPolyInt, eval₂_add, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_C]
  simpa [IsScalarTower.algebraMap_apply (𝓞 F) F P.CMField] using P.frobRoot_sq_add

/-- The Frobenius root as an element of `𝓞 K`. -/
def OrdinaryCMParams.frobRootInt (P : OrdinaryCMParams F p r m n a u) : 𝓞 P.CMField :=
  ⟨P.frobRoot, P.isIntegral_frobRoot⟩

/-- Since `m ∣ (2 + c)` and `m^2 ∣ (1 + c + q^b)`, `(π - 1) / m` is integral (`DR80 L3240–3246`). -/
theorem OrdinaryCMParams.isIntegral_frobRoot_sub_one_div_m (P : OrdinaryCMParams F p r m n a u) :
    IsIntegral ℤ ((P.frobRoot - 1) / (m : P.CMField)) := by
  have hm_sq_c : P.c + 2 ∈ levelSqIdeal F m := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_ofNat, P.c_mod_mSq, neg_add_cancel]
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hm_sq_c
  obtain ⟨d, hd⟩ := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ P.hp.pos)).mp P.qPow_mod_mSq.symm
  let a₁ : 𝓞 F := (m : 𝓞 F) * k; let a₀ : 𝓞 F := k + (d : 𝓞 F)
  have hm0 : (m : P.CMField) ≠ 0 := Nat.cast_ne_zero.mpr P.hm.ne'
  refine isIntegral_trans _ ⟨X ^ 2 + C a₁ * X + C a₀, monic_quad _ _, ?_⟩
  simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, a₁, a₀, map_add, map_mul, map_natCast,
    eval₂_natCast, IsScalarTower.algebraMap_apply (𝓞 F) F P.CMField, ← RingOfIntegers.coe_eq_algebraMap]
  have hc_eq : algebraMap F P.CMField (P.c : F) + 2 = (m : P.CMField) ^ 2 * algebraMap F P.CMField (k : F) := by
    simpa [IsScalarTower.algebraMap_apply (𝓞 F) F P.CMField, map_ofNat] using congrArg (algebraMap (𝓞 F) P.CMField) hk
  have hq_nat : P.qPow = m ^ 2 * d + 1 := by
    have : 1 ≤ p ^ (r * P.b) := Nat.one_le_pow _ _ P.hp.pos
    have : p ^ (r * P.b) - 1 = m ^ 2 * d := hd; change p ^ (r * P.b) = m ^ 2 * d + 1; omega
  have hq_eq : (P.qPow : P.CMField) - 1 = (m : P.CMField) ^ 2 * (d : P.CMField) := by
    have h1 : (P.qPow : P.CMField) = (m : P.CMField) ^ 2 * (d : P.CMField) + 1 := by exact_mod_cast hq_nat
    linear_combination h1
  apply mul_left_cancel₀ (pow_ne_zero 2 hm0); rw [mul_zero]
  have hrt := P.frobRoot_sq_add
  change P.frobRoot ^ 2 + algebraMap F P.CMField (P.c : F) * P.frobRoot + (P.qPow : P.CMField) = 0 at hrt
  field_simp; linear_combination -P.frobRoot * hc_eq - hq_eq + hrt

/-- Existence of `β ∈ 𝓞 K` with `star β = 1 - β` (for all primes `p`, including `p = 2`). -/
theorem OrdinaryCMParams.exists_beta_star_eq_one_sub (P : OrdinaryCMParams F p r m n a u) :
    ∃ β : 𝓞 P.CMField, star β = 1 - β := by
  let u₂ := P.c_unit_mod_two.unit
  obtain ⟨b₀, hb₀⟩ := Ideal.Quotient.mk_surjective (-(u₂⁻¹ : _) : 𝓞 F ⧸ Ideal.span {(2 : 𝓞 F)})
  have hmem : 1 + b₀ * P.c ∈ Ideal.span {(2 : 𝓞 F)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_one, map_mul, hb₀]
    change 1 + -(u₂⁻¹ : _) * (u₂ : 𝓞 F ⧸ Ideal.span {(2 : 𝓞 F)}) = 0; simp
  obtain ⟨a₀, ha₀⟩ := Ideal.mem_span_singleton.mp hmem
  refine ⟨algebraMap (𝓞 F) (𝓞 P.CMField) a₀ + algebraMap (𝓞 F) (𝓞 P.CMField) b₀ * P.frobRootInt, Subtype.ext ?_⟩
  have hroot : P.conjHom P.frobRoot = -algebraMap F P.CMField (P.c : F) - P.frobRoot := AdjoinRoot.liftAlgHom_root ..
  have ha₀' : 1 + algebraMap F P.CMField (b₀ : F) * algebraMap F P.CMField (P.c : F) =
      2 * algebraMap F P.CMField (a₀ : F) := by
    simpa [IsScalarTower.algebraMap_apply (𝓞 F) F P.CMField, map_ofNat] using congrArg (algebraMap (𝓞 F) P.CMField) ha₀
  change P.conjHom (algebraMap F P.CMField (a₀ : F) + algebraMap F P.CMField (b₀ : F) * P.frobRoot) =
    1 - (algebraMap F P.CMField (a₀ : F) + algebraMap F P.CMField (b₀ : F) * P.frobRoot)
  rw [map_add, map_mul, P.conjHom.commutes, P.conjHom.commutes, hroot]; linear_combination -ha₀'

end Lib.HilbertModularForms.Geometry.Igusa
