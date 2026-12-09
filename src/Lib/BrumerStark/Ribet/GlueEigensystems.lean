module

public import Lib.BrumerStark.Ribet.TotalFracDefs
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Lib.ClassField.Global.Chebotarev
import Lib.ClassField.Places.DecompositionCyclotomic
import Lib.ClassField.Places.ValuationSubrings
import Lib.Speed
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Glued Eigensystems: `𝕋_𝔐`-Closure, Determinant, and Trace (DK §9.2)

Proves the Chebotarev and adic-closure properties of the glued representation
`ρProd : Gal(New.Ω/F) →* GL₂(TotalFrac G)` (Dasgupta–Kakde §9.2, `dk.txt L3684–3717`):

* `nonempty_Mbar_of_not_isUnit`: when `Θ^# ∉ R_Ψˣ`, the index set `G.Mbar` is nonempty;
* `Tsub_dvd_pow_of_eig_dvd` and `mem_Tsub_of_congr_seq`: `G.eig_injective`, `G.finite`, and
  `E.isAdicComplete_Tsub` imply `𝕋_𝔐` is closed in `∏_{f ∈ Mbar} O'`;
* `det_ρProd_eq` and `trace_ρProd_mem_Tsub`: via `New.chebotarev`, `det ρ(σ) = ψ(σ) ε_cyc^{k-1}(σ)`
  and `Tr ρ(σ) ∈ 𝕋_𝔐` for every `σ ∈ Gal(New.Ω/F)`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra Matrix IsMulCommutative

namespace Lib.BrumerStark.Ribet

section GlueEigensystems

variable {ℓ : ℕ} [Fact ℓ.Prime]
  {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]
  {D : DKSData ℓ F H} {Sram : Finset (HeightOneSpectrum (𝓞 F))}
  {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O]
  {G' : Subgroup (H ≃ₐ[F] H)} {χ : G' →* Oˣ} {θ : chiComponent O (H ≃ₐ[F] H) G' χ} {m : ℕ}
  {E : EisensteinCongruenceDatum ℓ F H D Sram O G' χ θ m} [Algebra F New.Ω]

/-- When `Θ^#` is not a unit in `R_Ψ`, the eigenform index set `G.Mbar` is nonempty. -/
theorem nonempty_Mbar_of_not_isUnit (G : OrdinaryHilbertGaloisRepDatum E)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ)) : Nonempty G.Mbar := by
  by_contra h; rw [not_nonempty_iff] at h
  have h10 : (1 : E.Ttilde) = 0 := G.eig_injective (funext fun f ↦ h.elim f)
  have hW : (1 : E.W) = 0 := by simpa only [map_one, map_zero] using congrArg E.φ h10
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (by
    rw [← E.ker_algebraMap, RingHom.mem_ker, map_one, hW] :
      (1 : trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) ∈ Ideal.span {E.x * trivialZeroFreeTheta θ})
  exact hΘ_not_unit (isUnit_iff_exists_inv.mpr ⟨E.x * u, by linear_combination -hu⟩)

/-- Unconditional divisibility transfer from `∏_{f ∈ Mbar} O'` to `𝕋_𝔐` via Noetherianity of `O`
and `G.finite`: `∃ N`, `∀ r t`, `(∀ f, ℓ^(N + r) ∣ G.eig f t) → ℓ^r ∣ t` in `𝕋_𝔐`. -/
theorem Tsub_dvd_pow_of_eig_dvd [IsNoetherianRing O] (G : OrdinaryHilbertGaloisRepDatum E) :
    ∃ N : ℕ, ∀ (r : ℕ) (t : E.Tsub),
      (∀ f : G.Mbar, (ℓ : G.O') ^ (N + r) ∣ G.eig f (t : E.Ttilde)) → (ℓ : E.Tsub) ^ r ∣ t := by
  have := G.finite; obtain ⟨N, hN⟩ := exists_pow_smul_mem_of_pow_smul_mem (eigImageSubmodule G) (ℓ : O)
  refine ⟨N, fun r t ht ↦ ?_⟩; choose y hy using ht
  obtain ⟨s, hs⟩ := hN (N + r) y ⟨t, funext fun f ↦ by simp [hy f, Algebra.smul_def]⟩
  refine ⟨s, Subtype.ext (G.eig_injective (funext fun f ↦ ?_))⟩
  have hsf := congrFun hs f; simp only [Pi.smul_apply, Algebra.smul_def, map_pow, map_natCast] at hsf
  simp only [hy f, Subalgebra.coe_mul, Subalgebra.coe_pow, map_mul, map_pow, hsf, pow_add]
  rw [show G.eig f ((ℓ : E.Tsub) : E.Ttilde) = (ℓ : G.O') from map_natCast (G.eig f) ℓ]; ring

private lemma not_isUnit_ell_O' [Module.Finite ℤ_[ℓ] O] (G : OrdinaryHilbertGaloisRepDatum E) :
    ¬ IsUnit (ℓ : G.O') := by
  intro ⟨u, hu⟩
  let _ : Algebra ℤ_[ℓ] G.O' := RingHom.toAlgebra ((algebraMap O G.O').comp (algebraMap ℤ_[ℓ] O))
  have : IsScalarTower ℤ_[ℓ] O G.O' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := G.finite; have : Module.Finite ℤ_[ℓ] G.O' := Module.Finite.trans O G.O'
  have hℓ_nu : ¬ IsUnit (ℓ : ℤ_[ℓ]) := fun ⟨v, hv⟩ ↦
    (v.isUnit.map PadicInt.toZMod).ne_zero (by rw [hv, map_natCast, ZMod.natCast_self])
  have hsmul : (⊤ : Submodule ℤ_[ℓ] G.O') ≤ Ideal.span {(ℓ : ℤ_[ℓ])} • (⊤ : Submodule ℤ_[ℓ] G.O') :=
    fun x _ ↦ (show (ℓ : ℤ_[ℓ]) • ((u⁻¹ : (G.O')ˣ) * x) = x by
      rw [Algebra.smul_def, map_natCast, ← mul_assoc, ← hu, Units.mul_inv, one_mul]) ▸
      Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top
  have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {(ℓ : ℤ_[ℓ])}) ⊤
    Module.Finite.fg_top hsmul (by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal, Ideal.span_le]; simpa [IsLocalRing.mem_maximalIdeal] using hℓ_nu)
  exact one_ne_zero ((Submodule.mem_bot ℤ_[ℓ]).mp (hbot ▸ Submodule.mem_top))

private lemma exists_maxIdeal_pow_le_span_ell_pow [IsDomain O] [IsDiscreteValuationRing O]
    [Module.Finite ℤ_[ℓ] O] (G : OrdinaryHilbertGaloisRepDatum E) (n : ℕ) :
    ∃ M : ℕ, IsLocalRing.maximalIdeal G.O' ^ M ≤ Ideal.span {(ℓ : G.O') ^ n} := by
  have h0 : (ℓ : ℤ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  have h1 : algebraMap ℤ_[ℓ] O (ℓ : ℤ_[ℓ]) ≠ 0 :=
    fun h ↦ h0 (algebraMap_padicInt_injective_of_dvr (h.trans (map_zero _).symm))
  have h2 : (ℓ : G.O') ≠ 0 := fun h ↦ h1 (G.algebraMap_injective (by simpa only [map_natCast, map_zero] using h))
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible G.O'
  obtain ⟨e, u, he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h2 hϖ
  exact ⟨e * n, by rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, he, mul_pow,
    ← Units.val_pow_eq_pow_val, ← pow_mul, Ideal.span_singleton_mul_left_unit (Units.isUnit _)]⟩

private lemma finite_residue_O' [Module.Finite ℤ_[ℓ] O] (G : OrdinaryHilbertGaloisRepDatum E) :
    Finite (G.O' ⧸ IsLocalRing.maximalIdeal G.O') := by
  let _ : Algebra ℤ_[ℓ] G.O' := RingHom.toAlgebra ((algebraMap O G.O').comp (algebraMap ℤ_[ℓ] O))
  have : IsScalarTower ℤ_[ℓ] O G.O' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := G.finite; have : Module.Finite ℤ_[ℓ] G.O' := Module.Finite.trans O G.O'
  obtain ⟨k, s, hs⟩ := Module.Finite.exists_fin (R := ℤ_[ℓ]) (M := G.O')
  let q := Ideal.Quotient.mk (IsLocalRing.maximalIdeal G.O')
  have hℓ : (ℓ : G.O') ∈ IsLocalRing.maximalIdeal G.O' := (IsLocalRing.mem_maximalIdeal _).mpr (not_isUnit_ell_O' G)
  refine Finite.of_surjective (fun (v : Fin k → ZMod ℓ) ↦ ∑ i, (v i).val • q (s i)) fun y ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hx : x ∈ Submodule.span ℤ_[ℓ] (Set.range s) := hs ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hx; obtain ⟨c, hc⟩ := hx
  refine ⟨fun i ↦ PadicInt.toZMod (c i), ?_⟩
  rw [← hc, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨d, hd⟩ := (PadicInt.norm_lt_one_iff_dvd (c i - ((PadicInt.toZMod (c i)).val : ℤ_[ℓ]))).mp
    (PadicInt.not_isUnit_iff.mp fun hu ↦
      (hu.map PadicInt.toZMod).ne_zero (by rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]))
  have hzero : q ((ℓ : ℤ_[ℓ]) • (d • s i)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (by rw [Algebra.smul_def, map_natCast]; exact Ideal.mul_mem_right _ _ hℓ)
  have h1 : q (((PadicInt.toZMod (c i)).val : ℤ_[ℓ]) • s i) = (PadicInt.toZMod (c i)).val • q (s i) := by
    rw [Algebra.smul_def, map_mul, map_natCast, nsmul_eq_mul]; rfl
  rw [show c i = ((PadicInt.toZMod (c i)).val : ℤ_[ℓ]) + (ℓ : ℤ_[ℓ]) * d by linear_combination hd,
    add_smul, mul_smul, map_add, hzero, add_zero, h1]

private lemma eig_maximalIdeal_le (G : OrdinaryHilbertGaloisRepDatum E)
    [Module.Finite ℤ_[ℓ] O] (f : G.Mbar) :
    ∀ y ∈ IsLocalRing.maximalIdeal E.Tsub,
      G.eig f (y : E.Ttilde) ∈ IsLocalRing.maximalIdeal G.O' := by
  have := finite_residue_O' G
  let φf : E.Tsub →+* G.O' := (G.eig f).toRingHom.comp E.Tsub.val.toRingHom
  let Q : Ideal E.Tsub := (IsLocalRing.maximalIdeal G.O').comap φf
  have hQp : Q.IsPrime := Ideal.IsPrime.comap φf
  intro y hy; by_contra hyQ
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ ↦ Ideal.Quotient.mk (IsLocalRing.maximalIdeal G.O') (φf (y ^ n)))
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  have hmem : y ^ a * (y ^ (b - a) - 1) ∈ Q := by
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hlt.le]; dsimp only [Q]
    rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem, φf.map_sub, RingHom.map_sub, sub_eq_zero]; exact heq.symm
  have hpow := (hQp.mem_or_mem hmem).resolve_left fun ha ↦ hyQ (hQp.mem_of_pow_mem a ha)
  have h1 : (1 : E.Tsub) ∈ IsLocalRing.maximalIdeal E.Tsub := by
    simpa using Ideal.sub_mem _ (Ideal.pow_le_self (Nat.sub_ne_zero_of_lt hlt)
      (Ideal.pow_mem_pow hy (b - a))) (IsLocalRing.le_maximalIdeal hQp.ne_top hpow)
  exact (Ideal.IsMaximal.ne_top inferInstance) (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

/-- Closure of `𝕋_𝔐` inside `∏_{f ∈ Mbar} O'` (using `E.isAdicComplete_Tsub` and
`Tsub_dvd_pow_of_eig_dvd`): any `x : G.Mbar → G.O'` approximated by elements of `𝕋_𝔐` modulo
every power of `ℓ` lies in the image of `𝕋_𝔐`. -/
theorem mem_Tsub_of_congr_seq [IsDomain O] [IsDiscreteValuationRing O] [Module.Finite ℤ_[ℓ] O]
    (G : OrdinaryHilbertGaloisRepDatum E) (x : G.Mbar → G.O')
    (happrox : ∀ n : ℕ, ∃ t : E.Tsub, ∀ f : G.Mbar,
      (ℓ : G.O') ^ n ∣ x f - G.eig f (t : E.Ttilde)) :
    ∃ t : E.Tsub, ∀ f : G.Mbar, G.eig f (t : E.Ttilde) = x f := by
  obtain ⟨N, hN⟩ := Tsub_dvd_pow_of_eig_dvd G
  choose t ht using happrox
  let s : ℕ → E.Tsub := fun n ↦ t (N + n)
  have hℓ_sub : (ℓ : E.Tsub) ∈ IsLocalRing.maximalIdeal E.Tsub := by
    rw [IsLocalRing.mem_maximalIdeal]; intro hu
    obtain ⟨f₀⟩ : Nonempty G.Mbar := by_contra fun h ↦ one_ne_zero (Subtype.ext_iff.mpr
      (G.eig_injective (funext fun f ↦ (not_nonempty_iff.mp h).elim f)) : (1 : E.Tsub) = 0)
    exact not_isUnit_ell_O' G (by simpa using hu.map ((G.eig f₀).toRingHom.comp E.Tsub.val.toRingHom))
  have hcauchy : ∀ {m n : ℕ}, m ≤ n →
      s m ≡ s n [SMOD (IsLocalRing.maximalIdeal E.Tsub ^ m • ⊤ : Submodule E.Tsub E.Tsub)] := by
    intro m n hmn; rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
    obtain ⟨q, hq⟩ := hN m (s m - s n) fun f ↦
      (show G.eig f ((s m - s n : E.Tsub) : E.Ttilde) = (x f - G.eig f ((s n : E.Tsub) : E.Ttilde)) -
        (x f - G.eig f ((s m : E.Tsub) : E.Ttilde)) by simp [map_sub]) ▸
      dvd_sub ((pow_dvd_pow _ (Nat.add_le_add_left hmn N)).trans (ht (N + n) f)) (ht (N + m) f)
    exact hq ▸ Ideal.mul_mem_right q _ (Ideal.pow_mem_pow hℓ_sub m)
  obtain ⟨L, hL⟩ := E.isAdicComplete_Tsub.toIsPrecomplete.prec hcauchy
  refine ⟨L, fun f ↦ ?_⟩; symm; rw [← sub_eq_zero]
  refine (inferInstance : IsHausdorff (IsLocalRing.maximalIdeal G.O') G.O').haus _ fun n ↦ ?_
  rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top]
  have h1 : s n - L ∈ IsLocalRing.maximalIdeal E.Tsub ^ n := by
    have := hL n; rwa [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] at this
  have hmap : Ideal.map ((G.eig f).toRingHom.comp E.Tsub.val.toRingHom)
      (IsLocalRing.maximalIdeal E.Tsub ^ n) ≤ IsLocalRing.maximalIdeal G.O' ^ n := by
    rw [Ideal.map_pow]; exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr (eig_maximalIdeal_le G f)) n
  obtain ⟨c, hc⟩ := ht (N + n) f
  have h3 : x f - G.eig f ((s n : E.Tsub) : E.Ttilde) ∈ IsLocalRing.maximalIdeal G.O' ^ n := hc ▸
    Ideal.mul_mem_right c _ (Ideal.pow_le_pow_right (Nat.le_add_left n N)
      (Ideal.pow_mem_pow ((IsLocalRing.mem_maximalIdeal _).mpr (not_isUnit_ell_O' G)) (N + n)))
  exact (show x f - G.eig f (L : E.Ttilde) = (x f - G.eig f ((s n : E.Tsub) : E.Ttilde)) +
    G.eig f ((s n - L : E.Tsub) : E.Ttilde) by simp [map_sub]) ▸ Ideal.add_mem _ h3 (hmap (Ideal.mem_map_of_mem _ h1))

private lemma chebotarev_outside (D : DKSData ℓ F H) {W : Set Gal(New.Ω/F)}
    (hW : IsOpen W) (hW_ne : W.Nonempty) :
    ∃ v : HeightOneSpectrum (𝓞 F), v ∉ D.T ∧ (ℓ : 𝓞 F) ∉ v.asIdeal ∧ (Ideal.absNorm v.asIdeal).Prime ∧
      ∃ A : New.ClosurePlace, New.IsPlaceOver A v ∧ ∃ τ ∈ W, New.IsFrob A (Ideal.absNorm v.asIdeal) τ := by
  have hS : ((D.T : Set (HeightOneSpectrum (𝓞 F))) ∪ {v | (ℓ : 𝓞 F) ∈ v.asIdeal}).Finite :=
    D.T.finite_toSet.union ((Ideal.finite_factors (Ideal.span_singleton_eq_bot.ne.mpr
      (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero))).subset fun _ hv ↦
      Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv)))
  obtain ⟨v, hvS, hvq, A, hA, τ, hτW, hτ_frob, -⟩ := New.chebotarev hW hW_ne hS
  rw [Set.mem_union, Finset.mem_coe, Set.mem_ofPred_eq, not_or] at hvS
  exact ⟨v, hvS.1, hvS.2, hvq, A, hA, τ, hτW, hτ_frob⟩

omit [NumberField.IsTotallyReal F] [NumberField.IsCMField H] in
private lemma isOpen_ker_restrictNormal [Algebra H New.Ω] [IsScalarTower F H New.Ω] :
    IsOpen ((AlgEquiv.restrictNormalHom (F := F) (K₁ := New.Ω) H).ker : Set Gal(New.Ω/F)) := by
  let b := Module.finBasis F H
  rw [show ((AlgEquiv.restrictNormalHom (F := F) (K₁ := New.Ω) H).ker : Set Gal(New.Ω/F)) =
      ⋂ i, (MulAction.stabilizer Gal(New.Ω/F) (algebraMap H New.Ω (b i)) : Set Gal(New.Ω/F)) by
    ext g; simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_iInter, MulAction.mem_stabilizer_iff]
    refine ⟨fun hg i ↦ ?_, fun hg ↦ AlgEquiv.ext fun x ↦ (algebraMap H New.Ω).injective ?_⟩
    · change g (algebraMap H New.Ω (b i)) = algebraMap H New.Ω (b i)
      rw [← AlgEquiv.restrictNormal_commutes g H (b i)]
      change algebraMap H New.Ω (AlgEquiv.restrictNormalHom H g (b i)) = _; rw [hg, AlgEquiv.one_apply]
    · change algebraMap H New.Ω (AlgEquiv.restrictNormalHom H g x) = algebraMap H New.Ω x
      rw [show AlgEquiv.restrictNormalHom H g x = AlgEquiv.restrictNormal g H x from rfl,
        AlgEquiv.restrictNormal_commutes g H x, ← b.sum_repr x]
      simp only [map_sum, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F H New.Ω]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [g.commutes, show g (algebraMap H New.Ω (b i)) = g • algebraMap H New.Ω (b i) from rfl, hg i]]
  exact isOpen_iInter_of_finite fun i ↦ New.IsProGalois.isOpen_stabilizer _

private lemma restrictNormalHom_eq_galFrob [Algebra H New.Ω] [IsScalarTower F H New.Ω]
    (D : DKSData ℓ F H) {v : HeightOneSpectrum (𝓞 F)} (hvℓ : (ℓ : 𝓞 F) ∉ v.asIdeal)
    {A : New.ClosurePlace} (hA : New.IsPlaceOver A v) {τ : Gal(New.Ω/F)}
    (hτ : New.IsFrob A (Ideal.absNorm v.asIdeal) τ) : AlgEquiv.restrictNormalHom H τ = galFrob F H v := by
  obtain ⟨u, hu, hu_below⟩ := hA.exists_above (L := H)
  let Q : Ideal (𝓞 H) := u.asIdeal
  have hQlo : Q.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hu_below.symm⟩
  have : Algebra.IsUnramifiedAt (𝓞 F) Q := D.hram v hvℓ Q u.isPrime hQlo
  have : FaithfulSMul (H ≃ₐ[F] H) (𝓞 H) := ⟨fun {σ₁ σ₂} h ↦ AlgEquiv.ext fun y ↦ by
    obtain ⟨a, b', _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 H) y
    have ha : σ₁ (a : H) = σ₂ (a : H) := congrArg Subtype.val (h a)
    have hb' : σ₁ (b' : H) = σ₂ (b' : H) := congrArg Subtype.val (h b')
    change σ₁ ((a : H) / (b' : H)) = σ₂ ((a : H) / (b' : H)); rw [map_div₀, map_div₀, ha, hb']⟩
  have hτQ : IsArithFrobAt (𝓞 F) (AlgEquiv.restrictNormalHom H τ) Q := fun x ↦ by
    change (AlgEquiv.restrictNormalHom H τ) • x - x ^ Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) ∈ Q
    rw [show Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) = Ideal.absNorm v.asIdeal by
      rw [← hQlo.over, Ideal.absNorm_apply, Submodule.cardQuot_apply]]
    refine (hu _).mp ?_
    have hcoe : algebraMap H New.Ω
        ((((AlgEquiv.restrictNormalHom H τ) • x - x ^ Ideal.absNorm v.asIdeal : 𝓞 H) : H)) =
        τ • algebraMap H New.Ω (x : H) - (algebraMap H New.Ω (x : H)) ^ Ideal.absNorm v.asIdeal := by
      push_cast; congr 1
      change algebraMap H New.Ω (AlgEquiv.restrictNormal τ H (x : H)) = _
      exact AlgEquiv.restrictNormal_commutes τ H (x : H)
    exact hcoe ▸ hτ.valuation_sub_pow_lt_one
      ((A.valuation_le_one_iff _).mpr (New.Cohomology.algebraMap_ringOfIntegers_mem A x))
  exact IsArithFrobAt.eq_of_isUnramifiedAt
    (fun _ hx ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hx (h0 ▸ Q.zero_mem)) hτQ
    (TauCeti.ClassFieldTheory.ideleClassArtinMap_isArithFrobAt H v Q)

private lemma ell_mem_maximalIdeal_O' [Algebra H New.Ω] [IsScalarTower F H New.Ω]
    (G : OrdinaryHilbertGaloisRepDatum E) (f : G.Mbar) :
    (ℓ : G.O') ∈ IsLocalRing.maximalIdeal G.O' := by
  by_contra hℓ; let Kres := IsLocalRing.ResidueField G.O'
  have hℓ0 : (ℓ : Kres) ≠ 0 := by
    change IsLocalRing.residue G.O' (ℓ : G.O') ≠ 0; rwa [ne_eq, IsLocalRing.residue_eq_zero_iff]
  have hcz : CharZero Kres := by
    obtain ⟨p, _⟩ := CharP.exists Kres
    rcases CharP.char_is_prime_or_zero Kres p with hp_prime | rfl
    · exfalso; by_cases hpℓ : p = ℓ
      · exact hℓ0 (hpℓ ▸ CharP.cast_eq_zero Kres p)
      · have hpu : IsUnit (p : ℤ_[ℓ]) := by
          by_contra hnu
          obtain ⟨a, ha⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hnu)
          have hz := congrArg PadicInt.toZMod ha
          rw [map_natCast, map_mul, map_natCast, ZMod.natCast_self, zero_mul] at hz
          exact ((Nat.dvd_prime hp_prime).mp ((ZMod.natCast_eq_zero_iff p ℓ).mp hz)).elim
            (Fact.out : ℓ.Prime).ne_one (fun h ↦ hpℓ h.symm)
        let φ : ℤ_[ℓ] →+* Kres := (IsLocalRing.residue G.O').comp ((algebraMap O G.O').comp (algebraMap ℤ_[ℓ] O))
        exact (by simpa [φ] using hpu.map φ : IsUnit (p : Kres)).ne_zero (CharP.cast_eq_zero Kres p)
    · exact CharP.charP_to_charZero Kres
  obtain ⟨v, hvT, hvℓ, hv_prime, A, hA, τ, hτW, hτ_frob⟩ := chebotarev_outside D
    ((G.continuous f 1).inter (isOpen_ker_restrictNormal (F := F) (H := H))) ⟨1, fun _ _ ↦ by simp, by simp⟩
  have hdet1 : IsLocalRing.residue G.O' (G.ρ f τ : Matrix (Fin 2) (Fin 2) G.O').det = 1 := by
    have hmem (i j : Fin 2) : IsLocalRing.residue G.O' ((G.ρ f τ : Matrix (Fin 2) (Fin 2) G.O') i j) =
        IsLocalRing.residue G.O' ((1 : Matrix (Fin 2) (Fin 2) G.O') i j) := by
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]; simpa using hτW.1 i j
    rw [Matrix.det_fin_two, RingHom.map_sub, RingHom.map_mul, RingHom.map_mul,
      hmem 0 0, hmem 1 1, hmem 0 1, hmem 1 0]; simp
  have hfrob := G.frob_det f v hvT hvℓ A hA τ hτ_frob
  rw [show diamondChar F H (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) v = 1 by
    simp [diamondChar, (restrictNormalHom_eq_galFrob D hvℓ hA hτ_frob).symm.trans hτW.2, ← MonoidAlgebra.one_def],
    map_one, map_one, one_mul] at hfrob
  have hpow1 : ((Ideal.absNorm v.asIdeal ^ (E.k - 1) : ℕ) : Kres) = (1 : ℕ) := by
    have := congrArg (IsLocalRing.residue G.O') hfrob; rw [hdet1] at this; simpa [map_pow, map_natCast] using this.symm
  exact hv_prime.ne_one ((Nat.pow_eq_one.mp (Nat.cast_injective hpow1)).resolve_right (Nat.sub_ne_zero_of_lt E.one_lt_k))

/-- By Chebotarev (`New.chebotarev`) and `G.frob_det`, `det (ρProd σ) = ψ(σ) * ε_cyc^{k-1}(σ)`
for every `σ ∈ Gal(New.Ω/F)` (DK §9.2 (113), `dk.txt L3703–3717`). -/
theorem det_ρProd_eq [Algebra H New.Ω] [IsScalarTower F H New.Ω]
    (G : OrdinaryHilbertGaloisRepDatum E) (σ : Gal(New.Ω/F)) :
    (ρProd G σ : Matrix (Fin 2) (Fin 2) (TotalFrac G)).det =
      algebraMap (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) (TotalFrac G)
        (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) σ).val *
      TotalFrac.ofPadicIntHom G (epsPow E σ).val := by
  ext f
  have hlhs : ((ρProd G σ : Matrix (Fin 2) (Fin 2) (TotalFrac G)).det).val f =
      algebraMap G.O' (FractionRing G.O') (G.ρ f σ : Matrix (Fin 2) (Fin 2) G.O').det := by
    change TotalFrac.evalHom f (ρProd G σ : Matrix (Fin 2) (Fin 2) (TotalFrac G)).det = _
    rw [RingHom.map_det]; exact (RingHom.map_det (algebraMap G.O' (FractionRing G.O')) _).symm
  have hrhs : (algebraMap (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) (TotalFrac G)
        (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) σ).val *
      TotalFrac.ofPadicIntHom G (epsPow E σ).val).val f = algebraMap G.O' (FractionRing G.O')
        (G.eig f (algebraMap _ E.Ttilde (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) σ).val) *
        G.eig f (algebraMap O E.Ttilde (algebraMap ℤ_[ℓ] O (epsPow E σ).val))) := by
    simp [TotalFrac.ofPadicIntHom, TotalFrac.ofTtildeHom, RingHom.algebraMap_toAlgebra]
  rw [hlhs, hrhs]; congr 1; rw [← sub_eq_zero]
  refine (inferInstance : IsHausdorff (IsLocalRing.maximalIdeal G.O') G.O').haus _ fun n ↦ ?_
  rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top]
  let U : Set Gal(New.Ω/F) :=
    {g | ∀ i j : Fin 2, (G.ρ f g : Matrix (Fin 2) (Fin 2) G.O') i j -
      (1 : Matrix (Fin 2) (Fin 2) G.O') i j ∈ IsLocalRing.maximalIdeal G.O' ^ n} ∩
    ((AlgEquiv.restrictNormalHom (F := F) (K₁ := New.Ω) H).ker : Set Gal(New.Ω/F)) ∩
    ((New.cyclotomicCharMod (Γ := Gal(New.Ω/F)) New.Ω (ℓ ^ n)).ker : Set Gal(New.Ω/F))
  have hU_open : IsOpen U := ((G.continuous f n).inter isOpen_ker_restrictNormal).inter
    (Fact.out : IsOpen ((New.cyclotomicCharMod (Γ := Gal(New.Ω/F)) New.Ω (ℓ ^ n)).ker : Set Gal(New.Ω/F)))
  obtain ⟨v, hvT, hvℓ, _, A, hA, τ, hτW, hτ_frob⟩ := chebotarev_outside D
    (hU_open.preimage (continuous_const_mul σ⁻¹)) ⟨σ, by simp [U]⟩
  obtain ⟨⟨hτ₁, hτ₂⟩, hτ₃⟩ := hτW
  have hτeq : τ = σ * (σ⁻¹ * τ) := (mul_inv_cancel_left σ τ).symm
  have hτ_det : (G.ρ f τ : Matrix (Fin 2) (Fin 2) G.O').det =
      G.eig f (algebraMap _ E.Ttilde (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) τ).val) *
      G.eig f (algebraMap O E.Ttilde (algebraMap ℤ_[ℓ] O (epsPow E τ).val)) := by
    rw [G.frob_det f v hvT hvℓ A hA τ hτ_frob,
      show (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) τ).val =
        diamondChar F H _ v by simp [psiGal, diamondChar, restrictNormalHom_eq_galFrob D hvℓ hA hτ_frob],
      show (epsPow E τ).val = (Ideal.absNorm v.asIdeal : ℤ_[ℓ]) ^ (E.k - 1) by
        simp [epsPow, New.IsFrob.cyclotomicChar_eq ℓ hτ_frob (hA.valuation_natCast_eq_one_iff.mpr hvℓ)]]; simp
  have hdet_cong : (G.ρ f σ : Matrix (Fin 2) (Fin 2) G.O').det -
      (G.ρ f τ : Matrix (Fin 2) (Fin 2) G.O').det ∈ IsLocalRing.maximalIdeal G.O' ^ n := by
    have hmul : (G.ρ f τ : Matrix (Fin 2) (Fin 2) G.O') = (G.ρ f σ : Matrix (Fin 2) (Fin 2) G.O') *
        (G.ρ f (σ⁻¹ * τ) : Matrix (Fin 2) (Fin 2) G.O') := by rw [← Units.val_mul, ← map_mul, mul_inv_cancel_left]
    rw [hmul, Matrix.det_mul, ← mul_one_sub]; refine Ideal.mul_mem_left _ _ (neg_mem_iff.mp ?_)
    let q := Ideal.Quotient.mk (IsLocalRing.maximalIdeal G.O' ^ n)
    have hq (i j : Fin 2) : q ((G.ρ f (σ⁻¹ * τ) : Matrix (Fin 2) (Fin 2) G.O') i j) =
        q ((1 : Matrix (Fin 2) (Fin 2) G.O') i j) := Ideal.Quotient.eq.mpr (hτ₁ i j)
    rw [neg_sub, ← Ideal.Quotient.eq_zero_iff_mem, q.map_sub, q.map_one, sub_eq_zero,
      Matrix.det_fin_two, q.map_sub, q.map_mul, q.map_mul, hq 0 0, hq 1 1, hq 0 1, hq 1 0]; simp
  have hpsi_eq : psiGal (O := O) (G' := G') (χ := χ) (θ := θ) σ =
      psiGal (O := O) (G' := G') (χ := χ) (θ := θ) τ := by
    have hker : AlgEquiv.restrictNormalHom H (σ⁻¹ * τ) = 1 := hτ₂
    rw [hτeq, map_mul]; ext; simp [psiGal, hker, ← MonoidAlgebra.one_def]
  have heps_cong : (epsPow E τ).val - (epsPow E σ).val ∈ Ideal.span {(ℓ : ℤ_[ℓ]) ^ n} := by
    have hker : New.cyclotomicCharMod (Γ := Gal(New.Ω/F)) New.Ω (ℓ ^ n) (σ⁻¹ * τ) = 1 := hτ₃
    obtain ⟨c, hc⟩ := (New.pow_dvd_cyclotomicChar_sub_iff (Γ := Gal(New.Ω/F)) (Ω := New.Ω) (l := ℓ)
      (σ := σ⁻¹ * τ) (q := 1) n).mpr (by simp [hker])
    have hpow : (ℓ : ℤ_[ℓ]) ^ n ∣ (epsPow E (σ⁻¹ * τ)).val - 1 := by
      change (ℓ : ℤ_[ℓ]) ^ n ∣ ((New.cyclotomicChar (Γ := Gal(New.Ω/F)) New.Ω ℓ (σ⁻¹ * τ)).val) ^ (E.k - 1) - 1
      rw [show (New.cyclotomicChar (Γ := Gal(New.Ω/F)) New.Ω ℓ (σ⁻¹ * τ)).val =
          1 + (ℓ : ℤ_[ℓ]) ^ n * c by simp only [Nat.cast_one] at hc; linear_combination hc,
        ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_add,
        map_one, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), zero_mul, add_zero, one_pow, sub_self]
    rw [hτeq, map_mul, Units.val_mul, show (epsPow E σ : ℤ_[ℓ]) * (epsPow E (σ⁻¹ * τ) : ℤ_[ℓ]) -
        (epsPow E σ : ℤ_[ℓ]) = (epsPow E σ : ℤ_[ℓ]) * ((epsPow E (σ⁻¹ * τ) : ℤ_[ℓ]) - 1) by ring]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton.mpr hpow)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp heps_cong
  have hrhs_cong : G.eig f (algebraMap _ E.Ttilde (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) τ).val) *
      G.eig f (algebraMap O E.Ttilde (algebraMap ℤ_[ℓ] O (epsPow E τ).val)) -
      G.eig f (algebraMap _ E.Ttilde (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) σ).val) *
      G.eig f (algebraMap O E.Ttilde (algebraMap ℤ_[ℓ] O (epsPow E σ).val)) ∈ IsLocalRing.maximalIdeal G.O' ^ n := by
    rw [← hpsi_eq, ← mul_sub, ← map_sub, ← map_sub, ← map_sub, hc, map_mul, map_pow, map_natCast,
      map_mul, map_pow, map_natCast, map_mul, map_pow, map_natCast]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (ell_mem_maximalIdeal_O' G f) n))
  rw [← sub_add_sub_cancel _ (G.ρ f τ : Matrix (Fin 2) (Fin 2) G.O').det _]
  exact Ideal.add_mem _ hdet_cong (by rw [hτ_det]; exact hrhs_cong)

/-- By Chebotarev (`New.chebotarev`), `G.frob_trace`, and `mem_Tsub_of_congr_seq`,
`Tr (ρProd σ) ∈ 𝕋_𝔐` for every `σ ∈ Gal(New.Ω/F)` (DK §9.2, `dk.txt L3715–3716`). -/
theorem trace_ρProd_mem_Tsub [IsDomain O] [IsDiscreteValuationRing O] [Module.Finite ℤ_[ℓ] O]
    (G : OrdinaryHilbertGaloisRepDatum E) (σ : Gal(New.Ω/F)) :
    ∃ t : E.Tsub, TotalFrac.ofTsubHom G t =
      (ρProd G σ : Matrix (Fin 2) (Fin 2) (TotalFrac G)).trace := by
  let x : G.Mbar → G.O' := fun f ↦ (G.ρ f σ : Matrix (Fin 2) (Fin 2) G.O').trace
  have happrox : ∀ n : ℕ, ∃ t : E.Tsub, ∀ f : G.Mbar, (ℓ : G.O') ^ n ∣ x f - G.eig f (t : E.Ttilde) := by
    intro n; choose M hM using fun f : G.Mbar ↦ exists_maxIdeal_pow_le_span_ell_pow G n
    let U : Set Gal(New.Ω/F) := ⋂ f : G.Mbar,
      {g | ∀ i j : Fin 2, (G.ρ f g : Matrix (Fin 2) (Fin 2) G.O') i j -
        (1 : Matrix (Fin 2) (Fin 2) G.O') i j ∈ IsLocalRing.maximalIdeal G.O' ^ M f}
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun f ↦ G.continuous f (M f)
    obtain ⟨v, hvT, hvℓ, _, A, hA, τ, hτW, hτ_frob⟩ := chebotarev_outside D
      (hU_open.preimage (continuous_const_mul σ⁻¹)) ⟨σ, by simp [U]⟩
    refine ⟨⟨E.T v, E.T_mem v hvT hvℓ⟩, fun f ↦ Ideal.mem_span_singleton.mp (hM f ?_)⟩
    change x f - G.eig f (E.T v) ∈ IsLocalRing.maximalIdeal G.O' ^ M f
    rw [← G.frob_trace f v hvT hvℓ A hA τ hτ_frob]
    have hτf : ∀ i j : Fin 2, (G.ρ f (σ⁻¹ * τ) : Matrix (Fin 2) (Fin 2) G.O') i j -
        (1 : Matrix (Fin 2) (Fin 2) G.O') i j ∈ IsLocalRing.maximalIdeal G.O' ^ M f := by simpa using Set.mem_iInter.mp hτW f
    have hmul : (G.ρ f τ : Matrix (Fin 2) (Fin 2) G.O') =
        (G.ρ f σ : Matrix (Fin 2) (Fin 2) G.O') * (G.ρ f (σ⁻¹ * τ) : Matrix (Fin 2) (Fin 2) G.O') := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel_left]
    dsimp [x]; rw [hmul, ← Matrix.trace_sub]; dsimp [Matrix.trace, Matrix.diag]
    refine Ideal.sum_mem _ fun i _ ↦ ?_
    have hsum : (G.ρ f σ : Matrix (Fin 2) (Fin 2) G.O') i i - ((G.ρ f σ : Matrix (Fin 2) (Fin 2) G.O') *
        (G.ρ f (σ⁻¹ * τ) : Matrix (Fin 2) (Fin 2) G.O')) i i = -∑ k : Fin 2, (G.ρ f σ : Matrix (Fin 2) (Fin 2) G.O') i k *
          ((G.ρ f (σ⁻¹ * τ) : Matrix (Fin 2) (Fin 2) G.O') k i - (1 : Matrix (Fin 2) (Fin 2) G.O') k i) := by
      fin_cases i <;> simp only [Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue] <;> norm_num
    exact hsum ▸ neg_mem (Ideal.sum_mem _ fun k _ ↦ Ideal.mul_mem_left _ _ (hτf k i))
  obtain ⟨t, ht⟩ := mem_Tsub_of_congr_seq G x happrox
  refine ⟨t, ?_⟩; ext f
  change algebraMap G.O' (FractionRing G.O') (G.eig f (t : E.Ttilde)) =
    TotalFrac.evalHom f (ρProd G σ : Matrix (Fin 2) (Fin 2) (TotalFrac G)).trace
  simp only [ht f, x, Matrix.trace_fin_two, map_add]; rfl

end GlueEigensystems

end Lib.BrumerStark.Ribet
