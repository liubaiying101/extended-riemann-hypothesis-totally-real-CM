module

public import Lib.BrumerStark.Galois.LocalCyclotomic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Local Norm as Product over `p`-Adic Embeddings

Evaluates the `ℓ`-adic cyclotomic character on `artinAt v (ideleAt v (principalIdele x))` for
`v ∣ ℓ` as the product `∏_{placeOfEmb (ι ∘ σ) = v} ι (σ x)` inside `PadicAlgCl ℓ`:
* `cyclotomicChar_artinAt_principalIdele`: bridges `LocalCyclotomic` (`charLift ε_ℓ ∘ artinAt v`)
  into `DirichletConst` for `Irreducibility` and `RibetWrench`.
* `exists_complexEmb_placeOfEmb_eq`: every finite place `v ∣ ℓ` is induced by some `σ : K →+* ℂ`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped NumberField

namespace Lib.BrumerStark.Galois

private def locFieldEquivOfEq {K : Type} [Field K] [NumberField K]
    {w₁ w₂ : New.FinPlace K} (h : w₁ = w₂) : New.LocField w₁ ≃+* New.LocField w₂ :=
  h ▸ RingEquiv.refl _

private lemma continuous_locFieldEquivOfEq {K : Type} [Field K] [NumberField K]
    {w₁ w₂ : New.FinPlace K} (h : w₁ = w₂) : Continuous (locFieldEquivOfEq h) := by
  subst h; exact continuous_id

private lemma continuous_locFieldEquivOfEq_symm {K : Type} [Field K] [NumberField K]
    {w₁ w₂ : New.FinPlace K} (h : w₁ = w₂) : Continuous (locFieldEquivOfEq h).symm := by
  subst h; exact continuous_id

private lemma locFieldEquivOfEq_eq_cast {K : Type} [Field K] [NumberField K]
    {w₁ w₂ : New.FinPlace K} (h : w₁ = w₂) (z : New.LocField w₁) :
    locFieldEquivOfEq h z = cast (congrArg New.LocField h) z := by
  subst h; rfl

private lemma locFieldEquivOfEq_algebraMap {K : Type} [Field K] [NumberField K]
    {w₁ w₂ : New.FinPlace K} (h : w₁ = w₂) (y : K) :
    locFieldEquivOfEq h (algebraMap K (New.LocField w₁) y) = algebraMap K (New.LocField w₂) y := by
  subst h; rfl

/-- The canonical continuous ring homomorphism `φ_ℚ : LocField (placeOfEmb (ℚ → ℚ_[ℓ])) →+* ℚ_[ℓ]`
is a homeomorphic ring isomorphism `LocField v_ℓ ≃+* ℚ_[ℓ]`. -/
private lemma placeOfEmbExtension_rat_bijective_and_contInv (ℓ : ℕ) [Fact ℓ.Prime] :
    let vℓ := New.placeOfEmb (algebraMap ℚ ℚ_[ℓ])
    let φ := New.placeOfEmbExtension (algebraMap ℚ ℚ_[ℓ])
    ∃ e : New.LocField vℓ ≃+* ℚ_[ℓ],
      (∀ z, e z = φ z) ∧ Continuous e.symm := by
  let vℓ := New.placeOfEmb (algebraMap ℚ ℚ_[ℓ])
  let φ : New.LocField vℓ →+* ℚ_[ℓ] := New.placeOfEmbExtension (algebraMap ℚ ℚ_[ℓ])
  have hφ_cont : Continuous φ := New.continuous_placeOfEmbExtension (algebraMap ℚ ℚ_[ℓ])
  have hφ_eqv := New.valuation_comap_placeOfEmbExtension_isEquiv (algebraMap ℚ ℚ_[ℓ])
  have hℓ_vlt : Valued.v (ℓ : New.LocField vℓ) < 1 := by
    have h1 := New.v_algebraMap_eq_intValuation (w := vℓ) (ℓ : 𝓞 ℚ)
    have h2 : vℓ.intValuation (ℓ : 𝓞 ℚ) < 1 :=
      (HeightOneSpectrum.intValuation_lt_one_iff_mem _ _).mpr
        (New.natCast_mem_placeOfEmb (algebraMap ℚ ℚ_[ℓ]))
    simpa using h1.trans_lt h2
  have hℓ_vle : Valued.v (ℓ : New.LocField vℓ) ≤ WithZero.exp (-1 : ℤ) := by
    by_cases h0 : Valued.v (ℓ : New.LocField vℓ) = 0
    · rw [h0]; exact zero_le
    · rcases WithZero.ne_zero_iff_exists.mp h0 with ⟨k, hk⟩
      have hk' : WithZero.exp k.toAdd = Valued.v (ℓ : New.LocField vℓ) := hk
      rw [← hk'] at hℓ_vlt ⊢; rw [WithZero.exp_le_exp]
      have : k.toAdd < 0 := by simpa [← WithZero.exp_zero, WithZero.exp_lt_exp] using hℓ_vlt
      omega
  have hφ_surj : Function.Surjective φ := by
    intro y
    have happrox : ∀ n : ℕ, ∃ q : ℚ, ‖(q : ℚ_[ℓ]) - y‖ < (ℓ : ℝ) ^ (-(n : ℤ)) := fun n ↦ by
      have hpos : (0 : ℝ) < (ℓ : ℝ) ^ (-(n : ℤ)) :=
        zpow_pos (Nat.cast_pos.mpr (Fact.out : ℓ.Prime).pos) _
      obtain ⟨q, hq⟩ := Padic.rat_dense ℓ y hpos
      exact ⟨q, by rwa [norm_sub_rev]⟩
    choose q hq using happrox
    have hq_tend : Filter.Tendsto (fun n ↦ (q n : ℚ_[ℓ])) Filter.atTop (nhds y) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hℓ_gt : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hℓ_gt)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm]
      calc ‖(q n : ℚ_[ℓ]) - y‖ < (ℓ : ℝ) ^ (-(n : ℤ)) := hq n
        _ ≤ (ℓ : ℝ) ^ (-(N : ℤ)) := zpow_le_zpow_right₀ hℓ_gt.le (by omega)
        _ = ((ℓ : ℝ)⁻¹) ^ N := by rw [zpow_neg, zpow_natCast, inv_pow]
        _ < ε := hN
    have hcauchy : CauchySeq (fun n ↦ (q n : New.LocField vℓ)) := by
      rw [cauchySeq_iff, (Valued.hasBasis_uniformity (New.LocField vℓ) (WithZero (Multiplicative ℤ))).forall_iff
        (fun _ _ hSub ⟨N, hN⟩ ↦ ⟨N, fun m hm n hn ↦ hSub (hN m hm n hn)⟩)]
      intro γ _
      have hγ_ne : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 :=
        (map_ne_zero_iff _ MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective).mpr γ.ne_zero
      rcases WithZero.ne_zero_iff_exists.mp hγ_ne with ⟨g₀, hg₀⟩
      let M : ℕ := Int.toNat (-g₀.toAdd) + 1
      refine ⟨M + 1, fun m hm n hn ↦ ?_⟩
      show Valued.v.restrict ((q n : New.LocField vℓ) - (q m : New.LocField vℓ)) < γ.1
      rw [Valuation.restrict_lt_iff_lt_embedding]
      have hnorm_diff : ‖φ ((q n : New.LocField vℓ) - (q m : New.LocField vℓ))‖ ≤
          ‖φ ((ℓ : New.LocField vℓ) ^ M)‖ := by
        rw [map_sub, map_ratCast, map_ratCast, map_pow, map_natCast, norm_pow, Padic.norm_p,
          inv_pow, ← zpow_natCast, ← zpow_neg]
        have h1 : ‖(q n : ℚ_[ℓ]) - y‖ ≤ (ℓ : ℝ) ^ (-(M : ℤ)) :=
          (hq n).le.trans (zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : ℓ.Prime).one_lt.le) (by omega))
        have h2 : ‖(q m : ℚ_[ℓ]) - y‖ ≤ (ℓ : ℝ) ^ (-(M : ℤ)) :=
          (hq m).le.trans (zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : ℓ.Prime).one_lt.le) (by omega))
        have hsub : (q n : ℚ_[ℓ]) - (q m : ℚ_[ℓ]) = ((q n : ℚ_[ℓ]) - y) + -((q m : ℚ_[ℓ]) - y) := by ring
        rw [hsub]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (by rwa [norm_neg]))
      have hv_le : Valued.v ((q n : New.LocField vℓ) - (q m : New.LocField vℓ)) ≤
          Valued.v ((ℓ : New.LocField vℓ) ^ M) := (hφ_eqv _ _).mp (NNReal.coe_le_coe.mp hnorm_diff)
      calc Valued.v ((q n : New.LocField vℓ) - (q m : New.LocField vℓ))
          ≤ Valued.v ((ℓ : New.LocField vℓ) ^ M) := hv_le
        _ = Valued.v (ℓ : New.LocField vℓ) ^ M := map_pow _ _ _
        _ ≤ WithZero.exp (-1 : ℤ) ^ M := pow_le_pow_left' hℓ_vle M
        _ = WithZero.exp (-(M : ℤ)) := by rw [← WithZero.exp_nsmul]; congr 1; simp
        _ < MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := by
            rw [← hg₀]; change WithZero.exp _ < WithZero.exp g₀.toAdd
            rw [WithZero.exp_lt_exp]; omega
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hφz : Filter.Tendsto (fun n ↦ (q n : ℚ_[ℓ])) Filter.atTop (nhds (φ z)) := by
      simpa only [Function.comp_def, map_ratCast] using (hφ_cont.tendsto z).comp hz
    exact ⟨z, tendsto_nhds_unique hφz hq_tend⟩
  let e : New.LocField vℓ ≃+* ℚ_[ℓ] := RingEquiv.ofBijective φ ⟨φ.injective, hφ_surj⟩
  refine ⟨e, fun _ ↦ rfl, continuous_of_continuousAt_zero e.symm.toAddMonoidHom ?_⟩
  rw [ContinuousAt, map_zero, Filter.tendsto_iff_forall_eventually_mem]
  intro s hs
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hs
  have hγ_ne : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 :=
    (map_ne_zero_iff _ MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective).mpr γ.ne_zero
  rcases WithZero.ne_zero_iff_exists.mp hγ_ne with ⟨g₀, hg₀⟩
  let M : ℕ := Int.toNat (-g₀.toAdd) + 1
  have hpos : (0 : ℝ) < (ℓ : ℝ) ^ (-(M : ℤ)) :=
    zpow_pos (Nat.cast_pos.mpr (Fact.out : ℓ.Prime).pos) _
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℚ_[ℓ]) hpos) fun y hy ↦ hγ ?_
  show Valued.v.restrict (e.symm y) < γ.1
  rw [Valuation.restrict_lt_iff_lt_embedding]
  have hnorm : ‖φ (e.symm y)‖ ≤ ‖φ ((ℓ : New.LocField vℓ) ^ M)‖ := by
    have he : φ (e.symm y) = y := e.apply_symm_apply y
    rw [he, map_pow, map_natCast, norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
    exact (by simpa [Metric.mem_ball, dist_zero_right] using hy : ‖y‖ < (ℓ : ℝ) ^ (-(M : ℤ))).le
  have hv_le : Valued.v (e.symm y) ≤ Valued.v ((ℓ : New.LocField vℓ) ^ M) :=
    (hφ_eqv _ _).mp (NNReal.coe_le_coe.mp hnorm)
  calc Valued.v (e.symm y) ≤ Valued.v ((ℓ : New.LocField vℓ) ^ M) := hv_le
    _ = Valued.v (ℓ : New.LocField vℓ) ^ M := map_pow _ _ _
    _ ≤ WithZero.exp (-1 : ℤ) ^ M := pow_le_pow_left' hℓ_vle M
    _ = WithZero.exp (-(M : ℤ)) := by rw [← WithZero.exp_nsmul]; congr 1; simp
    _ < MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := by
        rw [← hg₀]; change WithZero.exp _ < WithZero.exp g₀.toAdd
        rw [WithZero.exp_lt_exp]; omega

/-- Continuity of any ring homomorphism `LocField v →+* PadicAlgCl ℓ` compatible with
`LocField (v.below ℚ) ≃+* ℚ_[ℓ]` for `v ∣ ℓ`. -/
private lemma continuous_local_algHom {ℓ : ℕ} [Fact ℓ.Prime] {K : Type} [Field K] [NumberField K]
    {v : New.FinPlace K} (hbel : v.below ℚ = New.placeOfEmb (algebraMap ℚ ℚ_[ℓ]))
    (τ : New.LocField v →+* PadicAlgCl ℓ)
    (hτ : ∀ c : New.LocField (v.below ℚ),
      τ (New.locMap (algebraMap ℚ K) rfl c) =
        algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)
          (New.placeOfEmbExtension (algebraMap ℚ ℚ_[ℓ]) (locFieldEquivOfEq hbel c))) :
    Continuous τ := by
  let V := New.LocField (v.below ℚ)
  let W := New.LocField v
  let _ : Algebra V W := (New.locMap (algebraMap ℚ K) rfl).toAlgebra
  obtain ⟨eℚ, heℚ_eq, heℚ_inv_cont⟩ := placeOfEmbExtension_rat_bijective_and_contInv ℓ
  let eV : V ≃+* ℚ_[ℓ] := (locFieldEquivOfEq hbel).trans eℚ
  have heV_eq : ∀ c : V,
      eV c = New.placeOfEmbExtension (algebraMap ℚ ℚ_[ℓ]) (locFieldEquivOfEq hbel c) :=
    fun c ↦ heℚ_eq _
  have heV_inv_cont : Continuous eV.symm :=
    (continuous_locFieldEquivOfEq_symm hbel).comp heℚ_inv_cont
  let _ : Algebra ℚ_[ℓ] W := ((New.locMap (algebraMap ℚ K) rfl).comp eV.symm.toRingHom).toAlgebra
  have hfin_VW : Module.Finite V W := (New.IsPlaceOver.finite_and_localNorm_eq_norm ℚ v).1
  have : Module.Finite ℚ_[ℓ] W := by
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := V) (M := W)
    refine Module.Finite.of_fg_top ⟨S, eq_top_iff.mpr fun w _ ↦ ?_⟩
    have hw : w ∈ Submodule.span V (S : Set W) := hS ▸ Submodule.mem_top
    refine Submodule.span_induction (fun x hx ↦ Submodule.subset_span hx) (by simp)
      (fun _ _ _ _ h1 h2 ↦ add_mem h1 h2) (fun c x _ hx ↦ ?_) hw
    have hsmul : c • x = (eV c) • x := by
      change (New.locMap (algebraMap ℚ K) rfl) c * x =
        (New.locMap (algebraMap ℚ K) rfl) (eV.symm (eV c)) * x
      rw [eV.symm_apply_apply]
    rw [hsmul]; exact Submodule.smul_mem _ _ hx
  have : ContinuousSMul ℚ_[ℓ] W := ⟨by
    have hmap : Continuous ((New.locMap (algebraMap ℚ K) rfl).comp eV.symm.toRingHom) :=
      (New.continuous_locMap (algebraMap ℚ K) rfl).comp heV_inv_cont
    exact continuous_mul.comp ((hmap.comp continuous_fst).prodMk continuous_snd)⟩
  let τLin : W →ₗ[ℚ_[ℓ]] PadicAlgCl ℓ :=
    { toFun := τ
      map_add' := τ.map_add
      map_smul' := fun r w ↦ by
        change τ ((New.locMap (algebraMap ℚ K) rfl) (eV.symm r) * w) = r • τ w
        rw [map_mul, hτ (eV.symm r), ← heV_eq, eV.apply_symm_apply, Algebra.smul_def] }
  exact LinearMap.continuous_of_finiteDimensional τLin

/-- Every local embedding `τ : LocField v →+* PadicAlgCl ℓ` compatible with `LocField (v.below ℚ)`
restricts on `K` to an embedding inducing `v`. -/
private lemma placeOfEmb_comp_local_algHom {ℓ : ℕ} [Fact ℓ.Prime] {K : Type} [Field K] [NumberField K]
    {v : New.FinPlace K} (hbel : v.below ℚ = New.placeOfEmb (algebraMap ℚ ℚ_[ℓ]))
    (τ : New.LocField v →+* PadicAlgCl ℓ)
    (hτ : ∀ c : New.LocField (v.below ℚ),
      τ (New.locMap (algebraMap ℚ K) rfl c) =
        algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)
          (New.placeOfEmbExtension (algebraMap ℚ ℚ_[ℓ]) (locFieldEquivOfEq hbel c))) :
    New.placeOfEmb (τ.comp (algebraMap K (New.LocField v))) = v := by
  let W := New.LocField v
  have hτ_cont : Continuous τ := continuous_local_algHom hbel τ hτ
  apply HeightOneSpectrum.ext
  refine (v.isMaximal.eq_of_le (New.placeOfEmb _).isPrime.ne_top fun a ha ↦ ?_).symm
  rw [New.mem_placeOfEmb]
  let z : W := algebraMap K W (a : K)
  have hva : Valued.v z < 1 := by
    rw [New.v_algebraMap_eq_intValuation]
    exact (HeightOneSpectrum.intValuation_lt_one_iff_mem v a).mpr ha
  have hz_tend : Filter.Tendsto (fun n : ℕ ↦ z ^ n) Filter.atTop (nhds (0 : W)) := by
    rw [Filter.tendsto_iff_forall_eventually_mem]
    intro s hs
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hs
    have hγ_ne : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 :=
      (map_ne_zero_iff _ MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective).mpr γ.ne_zero
    rcases WithZero.ne_zero_iff_exists.mp hγ_ne with ⟨g₀, hg₀⟩
    have hz_le : Valued.v z ≤ WithZero.exp (-1 : ℤ) := by
      by_cases hz0 : Valued.v z = 0
      · rw [hz0]; exact zero_le
      · rcases WithZero.ne_zero_iff_exists.mp hz0 with ⟨k, hk⟩
        have hk' : WithZero.exp k.toAdd = Valued.v z := hk
        rw [← hk'] at hva ⊢; rw [WithZero.exp_le_exp]
        have : k.toAdd < 0 := by simpa [← WithZero.exp_zero, WithZero.exp_lt_exp] using hva
        omega
    refine Filter.eventually_atTop.mpr ⟨Int.toNat (-g₀.toAdd) + 1, fun n hn ↦ hγ ?_⟩
    show Valued.v.restrict (z ^ n) < γ.1
    rw [Valuation.restrict_lt_iff_lt_embedding, map_pow]
    calc Valued.v z ^ n ≤ WithZero.exp (-1 : ℤ) ^ n := pow_le_pow_left' hz_le n
      _ = WithZero.exp (-(n : ℤ)) := by rw [← WithZero.exp_nsmul]; congr 1; simp
      _ < MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := by
          rw [← hg₀]; change WithZero.exp _ < WithZero.exp g₀.toAdd
          rw [WithZero.exp_lt_exp]; omega
  have hτz_tend : Filter.Tendsto (fun n : ℕ ↦ ‖τ z‖ ^ n) Filter.atTop (nhds (0 : ℝ)) := by
    have h1 := ((continuous_norm.comp hτ_cont).tendsto 0).comp hz_tend
    simpa [map_zero, norm_zero, Function.comp_def, map_pow, norm_pow] using h1
  by_contra hge
  have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto' hτz_tend fun n ↦ one_le_pow₀ (le_of_not_gt hge)
  linarith

/-- For any number field `K`, prime `ℓ`, isomorphism `ι : ℂ ≃+* PadicAlgCl ℓ`, finite place
`v ∣ ℓ`, and `x ∈ Kˣ` which is a local unit at `v`, the `ℓ`-adic cyclotomic character at
`artinAt v (ideleAt v (principalIdele x))` equals `ι (∏_{placeOfEmb (ι ∘ σ) = v} σ x)`. -/
theorem cyclotomicChar_artinAt_principalIdele {ℓ : ℕ} [Fact ℓ.Prime] {K : Type} [Field K]
    [NumberField K] [Algebra K New.Ω] (ι : ℂ ≃+* PadicAlgCl ℓ)
    {v : New.FinPlace K} (hv : (ℓ : 𝓞 K) ∈ v.asIdeal)
    (x : Kˣ) (hx : Valued.v (algebraMap K (New.LocField v) x.1) = 1) :
    letI := Classical.decEq (New.FinPlace K)
    algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)
        (charLift (isAdicContinuousChar_cyclotomicChar ℓ K)
          (New.artinAt Gal(New.Ω/K) v (New.ideleAt v (New.principalIdele x))) : ℤ_[ℓ]) =
      ι (∏ σ ∈ Finset.univ.filter (fun σ : K →+* ℂ ↦ New.placeOfEmb (ι.toRingHom.comp σ) = v), σ x.1) := by
  classical
  have hx_idele : Valued.v (New.ideleAt v (New.principalIdele x)).1 = 1 := hx
  have hcyc := cyclotomicChar_artinAt hv (New.ideleAt v (New.principalIdele x)) hx_idele
  rw [IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ)]
  change algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)
      (((charLift (isAdicContinuousChar_cyclotomicChar ℓ K)
        (New.artinAt Gal(New.Ω/K) v (New.ideleAt v (New.principalIdele x))) : ℤ_[ℓ]) : ℚ_[ℓ])) = _
  rw [hcyc]
  let vq : New.FinPlace ℚ := v.below ℚ
  have hbel : vq = New.placeOfEmb (algebraMap ℚ ℚ_[ℓ]) := below_rat_eq_placeOfEmb_rat hv
  let V := New.LocField vq
  let W := New.LocField v
  let _ : Algebra V W := (New.locMap (algebraMap ℚ K) rfl).toAlgebra
  obtain ⟨hfin_VW, hnorm_eq⟩ := New.IsPlaceOver.finite_and_localNorm_eq_norm ℚ v
  have hloc_norm : (New.localNorm ℚ v (New.ideleAt v (New.principalIdele x))).1 =
      Algebra.norm V (algebraMap K W x.1) :=
    congrArg Units.val (hnorm_eq (New.ideleAt v (New.principalIdele x)))
  let φV : V →+* ℚ_[ℓ] :=
    (New.placeOfEmbExtension (algebraMap ℚ ℚ_[ℓ])).comp (locFieldEquivOfEq hbel).toRingHom
  have hφV_cont : Continuous φV :=
    (New.continuous_placeOfEmbExtension (algebraMap ℚ ℚ_[ℓ])).comp (continuous_locFieldEquivOfEq hbel)
  let iV : V →+* PadicAlgCl ℓ := (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp φV
  have hiV_cont : Continuous iV := (continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp hφV_cont
  let _ : Algebra V (PadicAlgCl ℓ) := iV.toAlgebra
  have hLHS : algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)
      (New.placeOfEmbExtension (algebraMap ℚ ℚ_[ℓ])
        (cast (congrArg New.LocField hbel) (New.localNorm ℚ v (New.ideleAt v (New.principalIdele x))).1)) =
      algebraMap V (PadicAlgCl ℓ) (Algebra.norm V (algebraMap K W x.1)) := by
    rw [hloc_norm, ← locFieldEquivOfEq_eq_cast hbel]; rfl
  rw [hLHS, Algebra.norm_eq_prod_embeddings V (PadicAlgCl ℓ) (algebraMap K W x.1)]
  let toEmb : (W →ₐ[V] PadicAlgCl ℓ) →
      {σ : K →+* ℂ // New.placeOfEmb (ι.toRingHom.comp σ) = v} := fun τ ↦
    ⟨ι.symm.toRingHom.comp (τ.toRingHom.comp (algebraMap K W)), by
      have hcomp : ι.toRingHom.comp (ι.symm.toRingHom.comp (τ.toRingHom.comp (algebraMap K W))) =
          τ.toRingHom.comp (algebraMap K W) := by ext y; simp
      rw [hcomp]; exact placeOfEmb_comp_local_algHom hbel τ.toRingHom τ.commutes⟩
  let ofEmb : {σ : K →+* ℂ // New.placeOfEmb (ι.toRingHom.comp σ) = v} →
      (W →ₐ[V] PadicAlgCl ℓ) := fun ⟨σ, hσ⟩ ↦
    let σ' : K →+* PadicAlgCl ℓ := ι.toRingHom.comp σ
    let f : W →+* PadicAlgCl ℓ :=
      (New.placeOfEmbExtension σ').comp (locFieldEquivOfEq hσ.symm).toRingHom
    have hf_cont : Continuous f :=
      (New.continuous_placeOfEmbExtension σ').comp (continuous_locFieldEquivOfEq hσ.symm)
    { toRingHom := f
      commutes' := fun c ↦
        (vq.denseRange_algebraMap ℚ).eq (fun q ↦
          congrFun (congrArg DFunLike.coe (RingHom.ext_rat
            (f.comp ((New.locMap (algebraMap ℚ K) rfl).comp _)) (iV.comp _))) q)
          (hf_cont.comp (New.continuous_locMap (algebraMap ℚ K) rfl)) hiV_cont c }
  have hbij : Function.Bijective toEmb := by
    refine ⟨fun τ₁ τ₂ h ↦ ?_, fun s ↦ ⟨ofEmb s, ?_⟩⟩
    · apply AlgHom.ext
      exact (v.denseRange_algebraMap K).eq (fun y ↦ by
        have hy := congrArg (fun p : {σ : K →+* ℂ // _} ↦ ι (p.1 y)) h
        simpa [toEmb] using hy)
        (continuous_local_algHom hbel τ₁.toRingHom τ₁.commutes)
        (continuous_local_algHom hbel τ₂.toRingHom τ₂.commutes)
    · apply Subtype.ext; ext y
      rcases s with ⟨σ, hσ⟩
      have hf_K : (ofEmb ⟨σ, hσ⟩) (algebraMap K W y) = ι (σ y) := by
        change New.placeOfEmbExtension (ι.toRingHom.comp σ)
          (locFieldEquivOfEq hσ.symm (algebraMap K W y)) = _
        rw [locFieldEquivOfEq_algebraMap hσ.symm y]
        exact (New.exists_placeOfEmb_extension (ι.toRingHom.comp σ)).choose_spec.2.1 y
      change ι.symm ((ofEmb ⟨σ, hσ⟩) (algebraMap K W y)) = σ y
      rw [hf_K, ι.symm_apply_apply]
  let e : (W →ₐ[V] PadicAlgCl ℓ) ≃ {σ : K →+* ℂ // New.placeOfEmb (ι.toRingHom.comp σ) = v} :=
    Equiv.ofBijective toEmb hbij
  rw [map_prod, ← Finset.prod_coe_sort (Finset.univ.filter _)]
  let eSub : {σ : K →+* ℂ // New.placeOfEmb (ι.toRingHom.comp σ) = v} ≃
      ↥(Finset.univ.filter (fun σ : K →+* ℂ ↦ New.placeOfEmb (ι.toRingHom.comp σ) = v)) :=
    { toFun := fun ⟨σ, hσ⟩ ↦ ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩⟩
      invFun := fun ⟨σ, hσ⟩ ↦ ⟨σ, (Finset.mem_filter.mp hσ).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  refine Fintype.prod_equiv (e.trans eSub) _ _ fun τ ↦ ?_
  change τ (algebraMap K W x.1) = ι (ι.symm (τ (algebraMap K W x.1)))
  rw [ι.apply_symm_apply]

/-- Every finite place `v ∣ ℓ` of a number field `K` is induced by some complex embedding `σ : K →+* ℂ`
via `ι : ℂ ≃+* PadicAlgCl ℓ`. -/
lemma exists_complexEmb_placeOfEmb_eq {ℓ : ℕ} [Fact ℓ.Prime] {K : Type} [Field K] [NumberField K]
    (ι : ℂ ≃+* PadicAlgCl ℓ) {v : New.FinPlace K} (hv : (ℓ : 𝓞 K) ∈ v.asIdeal) :
    ∃ σ : K →+* ℂ, New.placeOfEmb (ι.toRingHom.comp σ) = v := by
  have hbel : v.below ℚ = New.placeOfEmb (algebraMap ℚ ℚ_[ℓ]) := below_rat_eq_placeOfEmb_rat hv
  let V := New.LocField (v.below ℚ)
  let W := New.LocField v
  let _ : Algebra V W := (New.locMap (algebraMap ℚ K) rfl).toAlgebra
  have : Module.Finite V W := (New.IsPlaceOver.finite_and_localNorm_eq_norm ℚ v).1
  let φV : V →+* ℚ_[ℓ] :=
    (New.placeOfEmbExtension (algebraMap ℚ ℚ_[ℓ])).comp (locFieldEquivOfEq hbel).toRingHom
  let _ : Algebra V (PadicAlgCl ℓ) := ((algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp φV).toAlgebra
  let τ : W →ₐ[V] PadicAlgCl ℓ := IsAlgClosed.lift
  refine ⟨ι.symm.toRingHom.comp (τ.toRingHom.comp (algebraMap K W)), ?_⟩
  have hcomp : ι.toRingHom.comp (ι.symm.toRingHom.comp (τ.toRingHom.comp (algebraMap K W))) =
      τ.toRingHom.comp (algebraMap K W) := by ext y; simp
  rw [hcomp]; exact placeOfEmb_comp_local_algHom hbel τ.toRingHom τ.commutes

end Lib.BrumerStark.Galois
