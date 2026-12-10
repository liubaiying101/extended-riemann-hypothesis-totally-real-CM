module

public import Lib.BrumerStark.ClassNumber.UnitsCM
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.RingTheory.SimpleRing.Principal
public import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
import Lib.LFunctions.Factorization
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.LFunctions.DedekindZeta.LeadingTerm
import TauCeti.NumberTheory.LFunctions.DedekindZeta.TrivialZeros

/-!
# Relative Dedekind Zeta Leading Term and Smoothed Odd `L`-Product

Establishes the analytic factorization at `s = 0` for a finite abelian CM extension `H / F` of a
totally real field `F` with maximal totally real subfield `H⁺ = cmMaximalReal F H`:

* `ζ_H^*(0) / ζ_{H⁺}^*(0) = ∏_{χ odd} L(χ, 0)` (reusing `TauCeti.LFunctions.LeadingTerm` and
  `New.Tower.dedekindZetaC_eq_prod_heckeLContinued`);
* Exact class-number expression `(h_H / h_{H⁺}) * 2^{[H⁺ : ℚ]} / (Q_H * w_H)`;
* `(∅, T)`-smoothed and `(S, T)`-smoothed odd `L`-value products `∏_{χ odd} L_{S,T}(χ, 0)`.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.LFunctions
open scoped NumberField

namespace Lib.BrumerStark.ClassNumber

variable (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- The finite set of odd characters `χ : Gal(H/F) →* ℂˣ` (`χ(c) = -1`). -/
def oddGalChars : Finset ((H ≃ₐ[F] H) →* ℂˣ) :=
  open Classical in Finset.univ.filter fun χ ↦ χ (cmConjAut F H) = -1

/-- The finite set of even characters `χ : Gal(H/F) →* ℂˣ` (`χ(c) = 1`). -/
def evenGalChars : Finset ((H ≃ₐ[F] H) →* ℂˣ) :=
  open Classical in Finset.univ.filter fun χ ↦ χ (cmConjAut F H) = 1

/-- Every character `χ : Gal(H/F) →* ℂˣ` takes value `1` or `-1` on complex conjugation. -/
theorem apply_cmConjAut_eq_one_or_neg_one (χ : (H ≃ₐ[F] H) →* ℂˣ) :
    χ (cmConjAut F H) = 1 ∨ χ (cmConjAut F H) = -1 := by
  let _ := ‹IsAbelianGalois F H›
  have hsq : (χ (cmConjAut F H) : ℂ) ^ 2 = 1 := by
    rw [sq, ← Units.val_mul, ← map_mul, cmConjAut_mul_self, map_one, Units.val_one]
  exact (sq_eq_one_iff.mp hsq).imp Units.ext Units.ext

/-- `Gal(H/F)^∨` partitions into `evenGalChars F H` and `oddGalChars F H`. -/
theorem evenGalChars_disjUnion_oddGalChars :
    Disjoint (evenGalChars F H) (oddGalChars F H) ∧
      evenGalChars F H ∪ oddGalChars F H = Finset.univ := by
  classical
  refine ⟨Finset.disjoint_left.mpr fun χ he ho ↦ ?_, Finset.eq_univ_iff_forall.mpr fun χ ↦ ?_⟩
  · have h1 : (χ (cmConjAut F H) : ℂ) = 1 := congrArg Units.val (Finset.mem_filter.mp he).2
    have h2 : (χ (cmConjAut F H) : ℂ) = -1 := congrArg Units.val (Finset.mem_filter.mp ho).2
    rw [h1] at h2; norm_num at h2
  · exact (apply_cmConjAut_eq_one_or_neg_one F H χ).elim
      (fun h ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      (fun h ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

private lemma galCharToHecke_eq_tower (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsAbelianGalois K L] (ρ : (L ≃ₐ[K] L) →* ℂˣ) :
    galCharToHecke K L ρ = New.Tower.galCharToHecke K L ρ := by
  ext c; rw [New.Tower.galCharToHecke_apply]; rfl

private lemma heckeLContinued_congr {K : Type} [Field K] [NumberField K]
    {χ₁ χ₂ : NumberField.HeckeCharacter (𝓞 K) K} (hχ : χ₁ = χ₂)
    {h₁ : HeckeCharacterIsFiniteOrder χ₁} {h₂ : HeckeCharacterIsFiniteOrder χ₂} (s : ℂ) :
    New.Tower.heckeLContinued χ₁ h₁ s = New.Tower.heckeLContinued χ₂ h₂ s := by subst hχ; rfl

open Classical in
private def evenGalCharsEquiv :
    ((cmMaximalReal F H ≃ₐ[F] cmMaximalReal F H) →* ℂˣ) ≃
      {χ : (H ≃ₐ[F] H) →* ℂˣ // χ ∈ evenGalChars F H} :=
  let φ := AlgEquiv.restrictNormalHom (F := F) (K₁ := H) (cmMaximalReal F H)
  have hφ_surj : Function.Surjective φ := AlgEquiv.restrictNormalHom_surjective _
  have hφ_ker : φ.ker = Subgroup.zpowers (cmConjAut F H) :=
    (IntermediateField.restrictNormalHom_ker (cmMaximalReal F H)).trans
      (IntermediateField.fixingSubgroup_fixedField (Subgroup.zpowers (cmConjAut F H)))
  have hcm : φ (cmConjAut F H) = 1 := MonoidHom.mem_ker.mp (hφ_ker ▸ Subgroup.mem_zpowers _)
  let e := QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj
  { toFun := fun ψ ↦ ⟨ψ.comp φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hcm]⟩⟩
    invFun := fun ⟨χ, hχ⟩ ↦ (QuotientGroup.lift φ.ker χ (by
      rw [hφ_ker, Subgroup.zpowers_le, MonoidHom.mem_ker]; exact (Finset.mem_filter.mp hχ).2)).comp e.symm.toMonoidHom
    left_inv := fun ψ ↦ MonoidHom.ext fun τ ↦ by
      obtain ⟨σ, rfl⟩ := hφ_surj τ; simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      rw [show φ σ = e (QuotientGroup.mk σ) from rfl, e.symm_apply_apply]; rfl
    right_inv := fun ⟨χ, _⟩ ↦ Subtype.ext <| MonoidHom.ext fun σ ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      rw [show φ σ = e (QuotientGroup.mk σ) from rfl, e.symm_apply_apply]; rfl }

private lemma prod_galChars_eq_cmMaximalReal_mul_odd (g : NumberField.HeckeCharacter (𝓞 F) F → ℂ) :
    (∏ χ : (H ≃ₐ[F] H) →* ℂˣ, g (galCharToHecke F H χ)) =
      (∏ ψ : (cmMaximalReal F H ≃ₐ[F] cmMaximalReal F H) →* ℂˣ, g (galCharToHecke F (cmMaximalReal F H) ψ)) *
        ∏ χ ∈ oddGalChars F H, g (galCharToHecke F H χ) := by
  classical
  obtain ⟨hdisj, hunion⟩ := evenGalChars_disjUnion_oddGalChars F H
  rw [← hunion, Finset.prod_union hdisj]; congr 1; rw [← Finset.prod_coe_sort (evenGalChars F H)]
  refine Fintype.prod_equiv (evenGalCharsEquiv F H).symm _ _ fun χ ↦ congrArg g (by
    ext c; have hcoe := congrArg Subtype.val ((evenGalCharsEquiv F H).apply_symm_apply χ)
    rw [← hcoe]; change (((evenGalCharsEquiv F H).symm χ) (AlgEquiv.restrictNormalHom _
      (TauCeti.ClassFieldTheory.ideleClassArtinMap F H c)) : ℂ) = _
    rw [TauCeti.ClassFieldTheory.algEquivRestrictNormalHom_ideleClassArtinMap]; rfl)

/-- On `ℂ \ {1}`, `ζ_H(s) = ζ_{H⁺}(s) * ∏_{χ odd} L(χ, s)`. -/
theorem dedekindZetaC_eq_mul_prod_odd {s : ℂ} (hs : s ≠ 1) :
    dedekindZetaC H s =
      dedekindZetaC (cmMaximalReal F H) s *
        ∏ χ ∈ oddGalChars F H,
          New.Tower.heckeLContinued (galCharToHecke F H χ)
            (galCharToHecke_isFiniteOrder F H χ) s := by
  classical
  let g : NumberField.HeckeCharacter (𝓞 F) F → ℂ := fun χ ↦ if h : HeckeCharacterIsFiniteOrder χ then New.Tower.heckeLContinued χ h s else 0
  have hg : ∀ (K : Type) [Field K] [NumberField K] [Algebra F K] [IsAbelianGalois F K] (ρ : (K ≃ₐ[F] K) →* ℂˣ),
      New.Tower.heckeLContinued (New.Tower.galCharToHecke F K ρ) (New.Tower.galCharToHecke_isFiniteOrder F K ρ) s = g (galCharToHecke F K ρ) :=
    fun K _ _ _ _ ρ ↦ (heckeLContinued_congr (h₂ := galCharToHecke_isFiniteOrder F K ρ) (galCharToHecke_eq_tower F K ρ).symm s).trans
      (by simp only [g, dite_eq_left (galCharToHecke_isFiniteOrder F K ρ)])
  rw [New.Tower.dedekindZetaC_eq_prod_heckeLContinued F H hs, New.Tower.dedekindZetaC_eq_prod_heckeLContinued F (cmMaximalReal F H) hs,
    Fintype.prod_congr _ _ (hg H), Fintype.prod_congr _ _ (hg (cmMaximalReal F H)), prod_galChars_eq_cmMaximalReal_mul_odd F H g]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun χ _ ↦ by simp only [g, dite_eq_left (galCharToHecke_isFiniteOrder F H χ)])

omit [IsAbelianGalois F H] in
private lemma rank_cmMaximalReal : NumberField.Units.rank H = NumberField.Units.rank (cmMaximalReal F H) := by
  have := rank_eq_finrank_maximalRealSubfield_sub_one H; have := finrank_cmMaximalReal F H
  have := NumberField.Units.rank_add_nrComplexPlaces_add_one (cmMaximalReal F H)
  have := NumberField.IsTotallyReal.nrComplexPlaces_eq_zero (K := cmMaximalReal F H); omega

/-- Relative leading term at `s = 0`:
`ζ_H^*(0) / ζ_{H⁺}^*(0) = ∏_{χ odd} L(χ, 0)`. -/
theorem meromorphicTrailingCoeffAt_dedekindZetaC_div_cmMaximalReal_zero :
    meromorphicTrailingCoeffAt (dedekindZetaC H) 0 /
        meromorphicTrailingCoeffAt (dedekindZetaC (cmMaximalReal F H)) 0 =
      ∏ χ ∈ oddGalChars F H,
        New.Tower.heckeLContinued (galCharToHecke F H χ)
          (galCharToHecke_isFiniteOrder F H χ) 0 := by
  classical
  let g : ℂ → ℂ := fun s ↦ ∏ χ ∈ oddGalChars F H, New.Tower.heckeLContinued (galCharToHecke F H χ) (galCharToHecke_isFiniteOrder F H χ) s
  have hgA : AnalyticAt ℂ g 0 := (Differentiable.fun_finsetProd fun χ hχ ↦ New.Tower.heckeLContinued_differentiable _ _ (by
    rw [galCharToHecke_eq_tower, ne_eq, New.Tower.galCharToHecke_eq_one_iff]
    intro h1; have hn := (Finset.mem_filter.mp hχ).2; rw [h1, MonoidHom.one_apply] at hn; exact absurd (congrArg Units.val hn) (by norm_num))).analyticAt 0
  have hf1A := analyticAt_dedekindZetaC (cmMaximalReal F H) zero_ne_one
  have heq : dedekindZetaC H =ᶠ[nhds (0 : ℂ)] (dedekindZetaC (cmMaximalReal F H) * g) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (zero_ne_one : (0 : ℂ) ≠ 1)] with s hs; exact dedekindZetaC_eq_mul_prod_odd F H hs
  have hord : meromorphicOrderAt (dedekindZetaC H) 0 = meromorphicOrderAt (dedekindZetaC (cmMaximalReal F H)) 0 + meromorphicOrderAt g 0 := by
    rw [meromorphicOrderAt_congr (heq.filter_mono nhdsWithin_le_nhds), meromorphicOrderAt_mul hf1A.meromorphicAt hgA.meromorphicAt]
  rw [meromorphicOrderAt_dedekindZetaC_zero, meromorphicOrderAt_dedekindZetaC_zero, ← rank_cmMaximalReal F H] at hord
  have hg_ord : meromorphicOrderAt g 0 = 0 := by
    rcases eq_or_ne (meromorphicOrderAt g 0) ⊤ with htop | hne
    · rw [htop] at hord; simp at hord
    · lift meromorphicOrderAt g 0 to ℤ using hne with k hk; rw [← WithTop.coe_add] at hord
      exact WithTop.coe_eq_coe.mpr (by have := WithTop.coe_injective hord; omega)
  have hg0_ne : g 0 ≠ 0 := (analyticOrderAt_eq_zero.mp (by rw [hgA.meromorphicOrderAt_eq] at hg_ord; simpa using hg_ord)).resolve_left fun h ↦ h hgA
  rw [meromorphicTrailingCoeffAt_congr_nhdsNE (heq.filter_mono nhdsWithin_le_nhds),
    hf1A.meromorphicAt.meromorphicTrailingCoeffAt_mul hgA.meromorphicAt, hgA.meromorphicTrailingCoeffAt_of_ne_zero hg0_ne,
    mul_div_cancel_left₀ _ (hf1A.meromorphicAt.meromorphicTrailingCoeffAt_ne_zero (by rw [meromorphicOrderAt_dedekindZetaC_zero]; exact WithTop.coe_ne_top))]

/-- Analytic class-number evaluation of the unsmoothed odd `L`-product at `s = 0`:
`∏_{χ odd} L(χ, 0) = (h_H / h_{H⁺}) * 2^{[H⁺ : ℚ]} / (Q_H * w_H)`. -/
theorem prod_odd_heckeLContinued_zero_eq_classNumber_ratio :
    ∏ χ ∈ oddGalChars F H,
        New.Tower.heckeLContinued (galCharToHecke F H χ)
          (galCharToHecke_isFiniteOrder F H χ) 0 =
      (((NumberField.classNumber H : ℝ) /
          (NumberField.classNumber (cmMaximalReal F H) : ℝ) *
          (2 : ℝ) ^ Module.finrank ℚ (cmMaximalReal F H) /
          ((hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ)) : ℝ) : ℂ) := by
  rw [← meromorphicTrailingCoeffAt_dedekindZetaC_div_cmMaximalReal_zero F H,
    meromorphicTrailingCoeffAt_dedekindZetaC_zero, meromorphicTrailingCoeffAt_dedekindZetaC_zero, neg_div_neg_eq, ← Complex.ofReal_div]
  congr 1; rw [torsionOrder_cmMaximalReal F H]
  have hreg := regulator_div_regulator_cmMaximalReal F H; have hd_pos : 1 ≤ Module.finrank ℚ (cmMaximalReal F H) := Module.finrank_pos
  have hh_ne : (NumberField.classNumber (cmMaximalReal F H) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NumberField.classNumber_pos _).ne'
  have hr_ne : NumberField.Units.regulator (cmMaximalReal F H) ≠ 0 := (NumberField.Units.regulator_pos _).ne'
  have hQ_ne : (hasseUnitIndex H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hasseUnitIndex_pos H).ne'
  have hw_ne : (NumberField.Units.torsionOrder H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NumberField.Units.torsionOrder_pos H).ne'
  have h2pow : (2 : ℝ) ^ (Module.finrank ℚ (cmMaximalReal F H) - 1) * 2 = (2 : ℝ) ^ Module.finrank ℚ (cmMaximalReal F H) := by rw [← pow_succ, Nat.sub_add_cancel hd_pos]
  rw [show ((NumberField.classNumber H : ℝ) * NumberField.Units.regulator H / (NumberField.Units.torsionOrder H : ℝ)) /
      ((NumberField.classNumber (cmMaximalReal F H) : ℝ) * NumberField.Units.regulator (cmMaximalReal F H) / ((2 : ℕ) : ℝ)) =
    (NumberField.classNumber H : ℝ) / (NumberField.classNumber (cmMaximalReal F H) : ℝ) *
      (NumberField.Units.regulator H / NumberField.Units.regulator (cmMaximalReal F H)) * (2 / (NumberField.Units.torsionOrder H : ℝ)) by push_cast; field_simp]
  rw [hreg, ← h2pow]; field_simp

private lemma prod_one_sub_char_eval_mul {Q : Type*} [CommGroup Q] [Fintype Q] (x : Q) (T : ℂ) :
    ∏ ψ : Q →* ℂˣ, (1 - T * (ψ x : ℂ)) = (1 - T ^ orderOf x) ^ (Fintype.card Q / orderOf x) := by
  classical
  have : NeZero (Monoid.exponent Q) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let K := Subgroup.zpowers x; let f := orderOf x; have hf : 0 < f := orderOf_pos x; have : NeZero f := ⟨hf.ne'⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * I / f); have hζ := Complex.isPrimitiveRoot_exp f hf.ne'
  let eR : Fin f ≃ rootsOfUnity f ℂ := Equiv.ofBijective
    (fun k ↦ ⟨Units.mk0 (ζ ^ k.val) (pow_ne_zero _ (hζ.ne_zero hf.ne')), by
      rw [_root_.mem_rootsOfUnity]; apply Units.ext; simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      rw [← pow_mul, mul_comm k.val f, pow_mul, hζ.pow_eq_one, one_pow]⟩)
    ⟨fun k₁ k₂ h ↦ Fin.ext (hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr k₁.isLt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr k₂.isLt)) (congrArg (fun u : rootsOfUnity f ℂ ↦ ((u : ℂˣ) : ℂ)) h)), fun ⟨u, hu⟩ ↦ by
      rw [_root_.mem_rootsOfUnity] at hu; obtain ⟨k, hk, hkeq⟩ := hζ.eq_pow_of_pow_eq_one (by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu)
      exact ⟨⟨k, hk⟩, Subtype.ext (Units.ext hkeq)⟩⟩
  let _ : Fintype (rootsOfUnity f ℂ) := Fintype.ofEquiv (Fin f) eR
  let rest : (Q →* ℂˣ) →* (K →* ℂˣ) := MonoidHom.domRestrictHom K ℂˣ
  have hcard_ker : Fintype.card rest.ker = Fintype.card Q / f := by
    have h1 : Fintype.card rest.ker = Nat.card (Q ⧸ K) := by rw [← Nat.card_eq_fintype_card]; exact CommGroup.card_domRestrictHom_ker (G := Q) ℂ K
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup K; rw [Nat.card_eq_fintype_card, Nat.card_zpowers, mul_comm] at h2
    exact h1 ▸ Nat.eq_div_of_mul_eq_right hf.ne' h2.symm
  have hfiber (φ : K →* ℂˣ) : (Finset.univ.filter fun ψ : Q →* ℂˣ ↦ rest ψ = φ).card = Fintype.card Q / f := by
    obtain ⟨ψ₀, rfl⟩ := MonoidHom.domRestrict_surjective (M := ℂ) K φ; rw [← hcard_ker, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun ⟨ψ, hψ⟩ ↦ ⟨ψ * ψ₀⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, (Finset.mem_filter.mp hψ).2, mul_inv_cancel]⟩
        invFun := fun ⟨k, hk⟩ ↦ ⟨k * ψ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_mul, MonoidHom.mem_ker.mp hk, one_mul]⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (inv_mul_cancel_right _ _)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (mul_inv_cancel_right _ _) }
  have hev_bij : Function.Bijective (fun φ : K →* ℂˣ ↦ (⟨φ ⟨x, Subgroup.mem_zpowers x⟩, by
      rw [_root_.mem_rootsOfUnity, ← map_pow, show (⟨x, Subgroup.mem_zpowers x⟩ : K) ^ f = 1 from Subtype.ext (pow_orderOf_eq_one x), map_one]⟩ : rootsOfUnity f ℂ)) := by
    have : HasEnoughRootsOfUnity ℂ (Monoid.exponent K) := HasEnoughRootsOfUnity.of_dvd ℂ (Monoid.exponent_submonoid_dvd K.toSubmonoid)
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun φ₁ φ₂ h ↦ ?_, ?_⟩
    · ext ⟨y, hy⟩; obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      have hp : (⟨x ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩ : K) = (⟨x, Subgroup.mem_zpowers x⟩ : K) ^ k := Subtype.ext rfl
      have hx : φ₁ ⟨x, Subgroup.mem_zpowers x⟩ = φ₂ ⟨x, Subgroup.mem_zpowers x⟩ := congrArg (fun u : rootsOfUnity f ℂ ↦ (u : ℂˣ)) h
      rw [hp, map_zpow, map_zpow, hx]
    · rw [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity K ℂ, Nat.card_zpowers, ← Fintype.card_congr eR, Fintype.card_fin]
  have hroots : ∏ u : rootsOfUnity f ℂ, (1 - T * ((u : ℂˣ) : ℂ)) = 1 - T ^ f := by
    rw [← Fintype.prod_equiv eR (fun k ↦ 1 - T * ζ ^ k.val) (fun u ↦ 1 - T * ((u : ℂˣ) : ℂ)) (fun _ ↦ rfl)]
    by_cases hT : T = 0
    · subst hT; simp [zero_pow hf.ne']
    · have hPQ : (Polynomial.X ^ f - 1 : Polynomial ℂ) = ∏ k : Fin f, (Polynomial.X - Polynomial.C (ζ ^ k.val)) :=
        Polynomial.eq_of_monic_of_dvd_of_natDegree_le (Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _) (Polynomial.monic_X_pow_sub_C 1 hf.ne')
          (Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr fun h ↦ hij (Fin.ext (hζ.injOn_pow
            (Finset.mem_coe.mpr (Finset.mem_range.mpr i.isLt)) (Finset.mem_coe.mpr (Finset.mem_range.mpr j.isLt)) h))))) fun k _ ↦ by
              rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]; simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
              rw [← pow_mul, mul_comm k.val f, pow_mul, hζ.pow_eq_one, one_pow, sub_self])
          (by rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _, ← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
              simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, le_rfl])
      have hev := congrArg (Polynomial.eval T⁻¹) hPQ.symm
      simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one] at hev
      have hmul : (∏ _k : Fin f, T) * (∏ k : Fin f, (T⁻¹ - ζ ^ k.val)) = T ^ f * (T⁻¹ ^ f - 1) := by rw [← hev, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← Finset.prod_mul_distrib] at hmul
      calc ∏ k : Fin f, (1 - T * ζ ^ k.val) = ∏ k : Fin f, T * (T⁻¹ - ζ ^ k.val) := Finset.prod_congr rfl fun _ _ ↦ by rw [mul_sub, mul_inv_cancel₀ hT]
        _ = T ^ f * (T⁻¹ ^ f - 1) := hmul
        _ = 1 - T ^ f := by rw [mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hT, one_pow]
  rw [← Finset.prod_fiberwise_of_maps_to (g := rest) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  have hinner (φ : K →* ℂˣ) : (∏ ψ ∈ Finset.univ.filter (fun ψ ↦ rest ψ = φ), (1 - T * (ψ x : ℂ))) = (1 - T * (φ ⟨x, Subgroup.mem_zpowers x⟩ : ℂ)) ^ (Fintype.card Q / f) := by
    refine (Finset.prod_congr rfl fun ψ hψ ↦ ?_).trans (by rw [Finset.prod_const, hfiber φ])
    simpa [rest] using congrArg (fun z : ℂ ↦ 1 - T * z) (congrArg (fun g : K →* ℂˣ ↦ (g ⟨x, Subgroup.mem_zpowers x⟩ : ℂ)) (Finset.mem_filter.mp hψ).2)
  rw [Finset.prod_congr rfl fun φ _ ↦ hinner φ, Finset.prod_pow]; congr 1
  exact (Fintype.prod_equiv (Equiv.ofBijective _ hev_bij) (fun φ ↦ 1 - T * (φ ⟨x, Subgroup.mem_zpowers x⟩ : ℂ)) (fun u ↦ 1 - T * ((u : ℂˣ) : ℂ)) (fun _ ↦ rfl)).trans hroots

private lemma orderOf_mk_inertia_eq_inertiaDeg {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
    {σ : Gal(L/K)} (hσ : IsArithFrobAt (𝓞 K) σ w.asIdeal) :
    orderOf (QuotientGroup.mk σ : Gal(L/K) ⧸ w.asIdeal.inertia Gal(L/K)) = w.asIdeal.inertiaDeg (𝓞 K) := by
  classical
  let Q := w.asIdeal; let f := Q.inertiaDeg (𝓞 K); let q := Nat.card (𝓞 K ⧸ Q.under (𝓞 K))
  have hunder : Q.under (𝓞 K) = v.asIdeal := (Ideal.over_def Q v.asIdeal).symm
  have : Q.IsMaximal := w.isMaximal; have : v.asIdeal.IsMaximal := v.isMaximal
  let _ : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q; have : Finite (𝓞 L ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  let _ : Fintype (𝓞 L ⧸ Q) := Fintype.ofFinite _
  have hq_gt : 1 < q := by
    rw [show q = v.asIdeal.absNorm by simp only [q, hunder, Ideal.absNorm_of_ne_bot v.ne_bot, Submodule.cardQuot_apply]]
    have h0 : v.asIdeal.absNorm ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
    have h1 : v.asIdeal.absNorm ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
    omega
  have hcardQ : Fintype.card (𝓞 L ⧸ Q) = q ^ f := by
    rw [← Nat.card_eq_fintype_card]; simpa only [Submodule.cardQuot_apply, q, hunder] using (Ideal.cardQuot_pow_inertiaDeg v.asIdeal Q).symm
  have hpow_iff (n : ℕ) : (QuotientGroup.mk σ : Gal(L/K) ⧸ Q.inertia Gal(L/K)) ^ n = 1 ↔ ∀ y : 𝓞 L ⧸ Q, y ^ (q ^ n) = y := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨fun hn y ↦ by obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y; exact (hσ.mk_pow_smul n x).symm.trans (Ideal.Quotient.eq.mpr (Ideal.mem_inertia.mp hn x)),
      fun hall ↦ Ideal.mem_inertia.mpr fun x ↦ Ideal.Quotient.eq.mp ((hσ.mk_pow_smul n x).trans (hall _))⟩
  refine (orderOf_eq_iff (Ideal.inertiaDeg_pos Q (𝓞 K))).mpr ⟨(hpow_iff f).mpr fun y ↦ by simpa [hcardQ] using FiniteField.pow_card y, fun m hmlt hmpos hpow ↦ ?_⟩
  have hqm_gt : 1 < q ^ m := Nat.one_lt_pow hmpos.ne' hq_gt; have hqm_lt : q ^ m < q ^ f := Nat.pow_lt_pow_right hq_gt hmlt
  let P : Polynomial (𝓞 L ⧸ Q) := Polynomial.X ^ (q ^ m) - Polynomial.X
  have hPne : P ≠ 0 := fun h0 ↦ one_ne_zero (by
    have hc := congrArg (fun p : Polynomial (𝓞 L ⧸ Q) ↦ p.coeff (q ^ m)) h0
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, ite_true, Polynomial.coeff_zero, ite_eq_right hqm_gt.ne'.symm, sub_zero] at hc; exact hc)
  have hcard_le : Fintype.card (𝓞 L ⧸ Q) ≤ P.natDegree := calc
    Fintype.card (𝓞 L ⧸ Q) ≤ P.roots.toFinset.card := Finset.card_le_card fun y _ ↦
      Multiset.mem_toFinset.mpr (by rw [Polynomial.mem_roots hPne, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]; exact (hpow_iff m).mp hpow y)
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
  have hdeg_le : P.natDegree ≤ q ^ m := (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le _) (Polynomial.natDegree_X_le.trans hqm_gt.le))
  omega

open scoped IsMulCommutative in
private lemma prod_one_sub_galChar_eq (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] (v : HeightOneSpectrum (𝓞 K)) (T : ℂ) :
    open Classical in
    ∏ ρ : (L ≃ₐ[K] L) →* ℂˣ, (1 - T * if (galCharToHecke K L ρ).IsUnramifiedAt v then (galCharToHecke K L ρ).localValue v else 0) =
      ∏ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 L), (1 - T ^ Q.inertiaDeg (𝓞 K)) := by
  classical
  obtain ⟨⟨Q₀, hQ₀p, hQ₀lo⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L)))
  let w : HeightOneSpectrum (𝓞 L) := ⟨Q₀, hQ₀p, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q₀⟩; have : w.asIdeal.LiesOver v.asIdeal := hQ₀lo
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K w.asIdeal w.ne_bot
  let I := w.asIdeal.inertia Gal(L/K); let f := w.asIdeal.inertiaDeg (𝓞 K); let r := (IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 L)).card
  have hRHS : ∏ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 L), (1 - T ^ Q.inertiaDeg (𝓞 K)) = (1 - T ^ f) ^ r := by
    rw [← Finset.prod_const (s := IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 L))]; refine Finset.prod_congr rfl fun Q hQ ↦ ?_
    rw [IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot] at hQ; have : Q.IsPrime := hQ.1; have : Q.LiesOver v.asIdeal := hQ.2
    rw [Ideal.inertiaDeg_eq_of_isGaloisGroup v.asIdeal Q w.asIdeal Gal(L/K)]
  have : v.asIdeal.IsMaximal := v.isMaximal; have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have : Algebra.HasSeparableResidueFieldsAt (𝓞 K) (𝓞 L) v.asIdeal := inferInstance
  have hfund : r * Nat.card I * f = Nat.card Gal(L/K) := by
    have hr : (v.asIdeal.primesOver (𝓞 L)).ncard = r := by rw [← IsDedekindDomain.coe_primesOverFinset v.ne_bot (𝓞 L), Set.ncard_coe_finset]
    simpa only [hr] using Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := Gal(L/K)) v.asIdeal w.asIdeal
  have hdiv : Fintype.card (Gal(L/K) ⧸ I) / f = r := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup I; simp_rw [Nat.card_eq_fintype_card] at hlag hfund
    have hq : Fintype.card (Gal(L/K) ⧸ I) = r * f := Nat.eq_of_mul_eq_mul_right Fintype.card_pos (by linarith [hlag, hfund])
    rw [hq, Nat.mul_div_cancel r (Ideal.inertiaDeg_pos w.asIdeal (𝓞 K))]
  have hsimp (ρ : (L ≃ₐ[K] L) →* ℂˣ) : (1 - T * if (galCharToHecke K L ρ).IsUnramifiedAt v then (galCharToHecke K L ρ).localValue v else 0) =
      if I ≤ ρ.ker then 1 - T * (ρ σ : ℂ) else 1 := by
    have heq := galCharToHecke_eq_tower K L ρ; have h1 := New.Tower.alpogeCoeff_asIdeal_eq (New.Tower.galCharToHecke K L ρ) (New.Tower.galCharToHecke_isFiniteOrder K L ρ) v
    have h2 := New.Tower.galCharToHecke_coeff_eq ρ v w hσ
    have hc : (if (galCharToHecke K L ρ).IsUnramifiedAt v then (galCharToHecke K L ρ).localValue v else 0) = if I ≤ ρ.ker then (ρ σ : ℂ) else 0 := by convert h1.symm.trans h2 using 2 <;> simp [heq]
    rw [hc]; split_ifs <;> simp
  simp_rw [hsimp, Finset.prod_ite, Finset.prod_const_one, mul_one]
  let e : ((Gal(L/K) ⧸ I) →* ℂˣ) ≃ {ρ : Gal(L/K) →* ℂˣ // I ≤ ρ.ker} :=
    { toFun := fun ψ ↦ ⟨ψ.comp (QuotientGroup.mk' I), fun g hg ↦ by rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).mpr hg, map_one]⟩
      invFun := fun ⟨ρ, hρ⟩ ↦ QuotientGroup.lift I ρ hρ
      left_inv := fun _ ↦ by ext g; rfl
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by ext g; rfl) }
  rw [Finset.prod_subtype (Finset.univ.filter fun ρ : Gal(L/K) →* ℂˣ ↦ I ≤ ρ.ker) (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))]
  have hpe : (∏ ρ : {ρ : Gal(L/K) →* ℂˣ // I ≤ ρ.ker}, (1 - T * (ρ.1 σ : ℂ))) = ∏ ψ : (Gal(L/K) ⧸ I) →* ℂˣ, (1 - T * (ψ (QuotientGroup.mk σ) : ℂ)) :=
    (Fintype.prod_equiv e _ _ fun _ ↦ rfl).symm
  have hchar := prod_one_sub_char_eval_mul (Q := Gal(L/K) ⧸ I) (QuotientGroup.mk σ) T
  have heq_prod : (∏ ψ : (Gal(L/K) ⧸ I) →* ℂˣ, (1 - T * (ψ (QuotientGroup.mk σ) : ℂ))) = (1 - T ^ f) ^ r := by
    convert hchar using 1; rw [orderOf_mk_inertia_eq_inertiaDeg v w hσ, hdiv]
  exact hpe.trans (heq_prod.trans hRHS.symm)

/-- Local `T`-smoothing Euler-factor ratio at a finite prime `v` of `F`:
`∏_{χ odd} (1 - Nv · χ(v)) = (∏_{w ∣ v in H} (1 - Nw)) / (∏_{w⁺ ∣ v in H⁺} (1 - Nw⁺))`. -/
theorem prod_odd_smoothingFactor_eq (v : HeightOneSpectrum (𝓞 F)) :
    open Classical in
    ∏ χ ∈ oddGalChars F H,
        ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ) *
          if (galCharToHecke F H χ).IsUnramifiedAt v then
            (galCharToHecke F H χ).localValue v
          else 0) =
      (∏ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 H),
          ((1 : ℂ) - (Ideal.absNorm Q : ℂ))) /
        (∏ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 (cmMaximalReal F H)),
          ((1 : ℂ) - (Ideal.absNorm Q : ℂ))) := by
  classical
  let g : NumberField.HeckeCharacter (𝓞 F) F → ℂ := fun χ ↦ (1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ) * if χ.IsUnramifiedAt v then χ.localValue v else 0
  have hH := prod_one_sub_galChar_eq F H v (Ideal.absNorm v.asIdeal : ℂ); have hHp := prod_one_sub_galChar_eq F (cmMaximalReal F H) v (Ideal.absNorm v.asIdeal : ℂ)
  have hnorm_eq : ∀ {L : Type} [Field L] [NumberField L] [Algebra F L],
      ∏ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 L), ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ) ^ Q.inertiaDeg (𝓞 F)) =
      ∏ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 L), ((1 : ℂ) - (Ideal.absNorm Q : ℂ)) := fun {L} _ _ _ ↦ Finset.prod_congr rfl fun Q hQ ↦ by
    have hm := (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 L)).mp hQ; have : Q.IsPrime := hm.1; have : Q.LiesOver v.asIdeal := hm.2
    rw [← Ideal.absNorm_pow_inertiaDeg v.asIdeal Q, Nat.cast_pow]
  rw [hnorm_eq] at hH hHp; have hsplit := prod_galChars_eq_cmMaximalReal_mul_odd F H g
  change (∏ χ : (H ≃ₐ[F] H) →* ℂˣ, _) = (∏ ψ : (cmMaximalReal F H ≃ₐ[F] cmMaximalReal F H) →* ℂˣ, _) * ∏ χ ∈ oddGalChars F H, g (galCharToHecke F H χ) at hsplit
  rw [hH, hHp] at hsplit
  have hden_ne : (∏ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 (cmMaximalReal F H)), ((1 : ℂ) - (Ideal.absNorm Q : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun Q hQ h0 ↦ ((IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot _).mp hQ).1.ne_top
      (Ideal.absNorm_eq_one_iff.mp (Nat.cast_injective (R := ℂ) (by simpa using (sub_eq_zero.mp h0).symm)))
  exact eq_div_of_mul_eq hden_ne (by linear_combination -hsplit)

omit [NumberField.IsTotallyReal F] [NumberField.IsCMField H] [IsAbelianGalois F H] in
private lemma prod_primesAboveFinset_eq {L : Type} [Field L] [NumberField L] [Algebra F L]
    (T : Finset (HeightOneSpectrum (𝓞 F))) (f : Ideal (𝓞 L) → ℂ) :
    ∏ w ∈ primesAboveFinset F L T, f w.asIdeal = ∏ v ∈ T, ∏ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 L), f Q := by
  classical
  rw [primesAboveFinset, Finset.prod_biUnion]
  · exact Finset.prod_congr rfl fun v _ ↦ by rw [Finset.prod_image (fun _ _ _ _ h ↦ Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)), Finset.prod_attach _ f]
  · intro v₁ _ v₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    rintro w hw₁ hw₂; obtain ⟨Q₁, _, rfl⟩ := Finset.mem_image.mp hw₁; obtain ⟨Q₂, _, hQeq⟩ := Finset.mem_image.mp hw₂
    have hm₁ := (IsDedekindDomain.mem_primesOverFinset_iff v₁.ne_bot (𝓞 L)).mp Q₁.2; have hm₂ := (IsDedekindDomain.mem_primesOverFinset_iff v₂.ne_bot (𝓞 L)).mp Q₂.2
    have heq : Q₁.1 = Q₂.1 := (congrArg HeightOneSpectrum.asIdeal hQeq).symm
    exact hne (HeightOneSpectrum.ext (hm₁.2.over.trans (heq ▸ hm₂.2.over.symm)))

/-- Global `(∅, T)`-smoothed odd `L`-product in terms of `ζ_H^*(0) / ζ_{H⁺}^*(0)` and the
smoothing norm factors over `primesAboveFinset`. -/
theorem prod_odd_smoothedLValueT_empty_eq (T : Finset (HeightOneSpectrum (𝓞 F))) :
    ∏ χ ∈ oddGalChars F H, smoothedLValueT F H ∅ T χ =
      (meromorphicTrailingCoeffAt (dedekindZetaC H) 0 /
          meromorphicTrailingCoeffAt (dedekindZetaC (cmMaximalReal F H)) 0) *
        ((∏ w ∈ primesAboveFinset F H T, ((1 : ℂ) - (Ideal.absNorm w.asIdeal : ℂ))) /
          (∏ w ∈ primesAboveFinset F (cmMaximalReal F H) T,
            ((1 : ℂ) - (Ideal.absNorm w.asIdeal : ℂ)))) := by
  classical
  have hterm (χ : (H ≃ₐ[F] H) →* ℂˣ) : smoothedLValueT F H ∅ T χ =
      New.Tower.heckeLContinued (galCharToHecke F H χ) (galCharToHecke_isFiniteOrder F H χ) 0 *
        ∏ v ∈ T, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ) * if (galCharToHecke F H χ).IsUnramifiedAt v then (galCharToHecke F H χ).localValue v else 0) := by simp [smoothedLValueT]
  simp_rw [hterm, Finset.prod_mul_distrib, meromorphicTrailingCoeffAt_dedekindZetaC_div_cmMaximalReal_zero]; congr 1; rw [Finset.prod_comm]
  simp_rw [prod_odd_smoothingFactor_eq F H, Finset.prod_div_distrib, prod_primesAboveFinset_eq F T (fun Q ↦ (1 : ℂ) - (Ideal.absNorm Q : ℂ))]

/-- Factorization of the `(S, T)`-smoothed odd `L`-product into the `(∅, T)`-smoothed product and
the `S`-depletion Euler factors over odd characters. -/
theorem prod_odd_smoothedLValueT_eq_mul_depletion
    (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    open Classical in
    ∏ χ ∈ oddGalChars F H, smoothedLValueT F H S T χ =
      (∏ χ ∈ oddGalChars F H, smoothedLValueT F H ∅ T χ) *
        ∏ χ ∈ oddGalChars F H, ∏ v ∈ S,
          ((1 : ℂ) - if (galCharToHecke F H χ).IsUnramifiedAt v then
            (galCharToHecke F H χ).localValue v
          else 0) := by
  classical
  rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun χ _ ↦ by simp [smoothedLValueT, mul_assoc, mul_comm, mul_left_comm]

end Lib.BrumerStark.ClassNumber
