module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.AffineComplement
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Auslander–Buchsbaum–Nagata Theorem and Effective Cartier Complements

Proves the Auslander–Buchsbaum–Nagata theorem that every regular local ring of arbitrary Krull
dimension is a unique factorization domain (`uniqueFactorizationMonoid_of_isRegularLocalRing`),
and deduces that the reduced complement of a nonempty affine open subscheme of a smooth integral
separated scheme over a field is an effective Cartier divisor (`isEffectiveCartier_compl_of_smooth`).

## Proof outline

For `uniqueFactorizationMonoid_of_isRegularLocalRing`, we induct on `d : ℕ` with
`ringKrullDim R ≤ d`:
* For `d = 0`, `R` is a field (or dimension `≤ 2`), handled by
  `TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid`.
* For `d + 1`, if `R` is not a field, pick a regular parameter `x ∈ 𝔪 \ 𝔪²`. Then `x` is prime,
  so by Nagata's criterion (`UniqueFactorizationMonoid.iff_localizationAway_of_prime`) it suffices
  to prove that `S := Localization.Away x` is a UFD, i.e. every height-1 prime `Q` of `S` is
  principal (`UniqueFactorizationMonoid.of_forall_isPrincipal_of_height_eq_one`).
* Every prime localization `S_P` is regular local of dimension `≤ d`, hence a UFD by induction;
  thus `Q` is locally free of rank `1`, hence projective over `S`.
* Over the regular local ring `R`, `I := Q ∩ R` has finite projective dimension, which upon flat
  base change to `S` and splitting along projective syzygies makes `Q ≃ₗ[S] S ⊗[R] I` stably free
  of rank `1`: `Q × (Fin a → S) ≃ₗ[S] (Fin (a + 1) → S)`.
* An elementary determinant identity (`isPrincipal_of_prod_fin_equiv`) shows that any stably free
  rank-1 ideal of a domain is principal.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Ideal IsLocalRing TensorProduct

namespace Lib.AlgebraicGeometry.AbelianVariety

universe u

section AlgebraHelpers

/-- For a flat `R`-algebra `S` and an ideal `I` of `R`, `S ⊗[R] I` is `S`-linearly isomorphic to
the extended ideal `I.map (algebraMap R S)`. -/
private def tensorIdealEquiv {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] (I : Ideal R) : (S ⊗[R] I) ≃ₗ[S] (I.map (algebraMap R S)) := by
  let ψ : S ⊗[R] I →ₗ[S] S :=
    (TensorProduct.AlgebraTensorModule.rid R S S).toLinearMap ∘ₗ
      AlgebraTensorModule.lTensor S S I.subtype
  have hψ_inj : Function.Injective ψ :=
    (TensorProduct.AlgebraTensorModule.rid R S S).injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap I.subtype I.injective_subtype)
  have hrange : LinearMap.range ψ = I.map (algebraMap R S) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      induction t with
      | tmul s a =>
        simp only [ψ, LinearMap.comp_apply, AlgebraTensorModule.lTensor_tmul, LinearEquiv.coe_coe,
          TensorProduct.AlgebraTensorModule.rid_tmul, Submodule.coe_subtype, Algebra.smul_def]
        exact Ideal.mul_mem_right s _ (Ideal.mem_map_of_mem _ a.2)
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
    · rw [Ideal.map, Ideal.span_le]
      rintro _ ⟨r, hr, rfl⟩
      refine ⟨1 ⊗ₜ[R] ⟨r, hr⟩, ?_⟩
      simp [ψ, Algebra.smul_def]
  exact (LinearEquiv.ofInjective ψ hψ_inj).trans (LinearEquiv.ofEq _ _ hrange)

/-- A nonzero principal ideal of an integral domain is isomorphic to the ring as a module. -/
private def principalIdealEquivSelf {S : Type*} [CommRing S] [IsDomain S] {g : S} (hg : g ≠ 0) :
    S ≃ₗ[S] Ideal.span ({g} : Set S) :=
  LinearEquiv.ofBijective
    { toFun := fun s ↦ ⟨s * g, Ideal.mul_mem_left _ s (Ideal.mem_span_singleton_self g)⟩
      map_add' := fun x y ↦ Subtype.ext (add_mul x y g)
      map_smul' := fun r x ↦ Subtype.ext (mul_assoc r x g) }
    ⟨fun x y h ↦ mul_right_cancel₀ hg (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hy
      exact ⟨s, Subtype.ext hs⟩⟩

/-- Every stably free rank-1 ideal of an integral domain is principal.

Given `e : (Q × (Fin a → S)) ≃ₗ[S] (Fin (a + 1) → S)`, let `C₀` be the `(a + 1) × (a + 1)` matrix
whose `j`-th row is `(q_j, y_j) := e⁻¹(e_j)`. Every entry of column `0` lies in `Q`, so
`d := det C₀ ∈ Q`. For any nonzero `r ∈ Q`, multiplying `C₀ * diag(1, r, ..., r)` by the matrix
with rows `e(r, 0), e(0, e_0), ..., e(0, e_{a-1})` gives `r • I_{a+1}`, and taking determinants
cancels `r ^ a` to express `r` as a multiple of `d`. -/
private theorem isPrincipal_of_prod_fin_equiv {S : Type*} [CommRing S] [IsDomain S]
    {Q : Ideal S} {a : ℕ} (e : (Q × (Fin a → S)) ≃ₗ[S] (Fin (a + 1) → S)) :
    Q.IsPrincipal := by
  classical
  let q : Fin (a + 1) → Q := fun j ↦ (e.symm (Pi.single j 1)).1
  let y : Fin (a + 1) → Fin a → S := fun j ↦ (e.symm (Pi.single j 1)).2
  let C₀ : Matrix (Fin (a + 1)) (Fin (a + 1)) S := fun j ↦ Fin.cons (q j : S) (y j)
  have hd : C₀.det ∈ Q := by
    rw [Matrix.det_apply]
    refine Ideal.sum_mem Q fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul, Fin.prod_univ_succ]
    exact Ideal.mul_mem_left Q _ (Ideal.mul_mem_right _ Q (q (σ 0)).2)
  refine ⟨C₀.det, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem Q).mpr hd)⟩
  intro r hr
  by_cases hr0 : r = 0
  · simp [hr0]
  let r' : Q := ⟨r, hr⟩
  let D : Matrix (Fin (a + 1)) (Fin (a + 1)) S :=
    Matrix.diagonal (Fin.cons 1 (fun _ : Fin a ↦ r))
  let Rmat : Matrix (Fin (a + 1)) (Fin (a + 1)) S :=
    Fin.cons (e (r', 0)) (fun i ↦ e (0, Pi.single i 1))
  have hmul : (C₀ * D) * Rmat = r • (1 : Matrix (Fin (a + 1)) (Fin (a + 1)) S) := by
    ext j k
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [D, Matrix.mul_diagonal]
    simp only [C₀, Rmat, Fin.cons_zero, Fin.cons_succ, mul_one]
    have h1 : (q j : S) * e (r', 0) k = r * e (q j, 0) k := by
      have hqr : (q j : S) • r' = r • q j := Subtype.ext (mul_comm _ _)
      have := congrFun (e.map_smul (q j : S) (r', 0)) k
      have h2 := congrFun (e.map_smul r (q j, (0 : Fin a → S))) k
      simp only [Prod.smul_mk, smul_zero, Pi.smul_apply, smul_eq_mul] at this h2
      rw [← this, hqr, h2]
    have h2 : ∑ i : Fin a, y j i * r * e (0, Pi.single i 1) k = r * e (0, y j) k := by
      have hsum : (∑ i : Fin a, y j i • ((0 : Q), Pi.single i (1 : S))) = (0, y j) := by
        refine Prod.ext ?_ (funext fun l ↦ ?_)
        · simp [Prod.fst_sum]
        · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      calc ∑ i : Fin a, y j i * r * e (0, Pi.single i 1) k
          = r * ∑ i : Fin a, y j i * e (0, Pi.single i 1) k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
        _ = r * e (∑ i : Fin a, y j i • ((0 : Q), Pi.single i (1 : S))) k := by
            congr 1
            rw [map_sum, Finset.sum_apply]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, Pi.smul_apply, smul_eq_mul]
        _ = r * e (0, y j) k := by rw [hsum]
    rw [h1, h2, ← mul_add, ← Pi.add_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have heq : (q j, y j) = e.symm (Pi.single j 1) := Prod.eta _
    rw [heq, e.apply_symm_apply]
    simp [Pi.single_apply, Matrix.one_apply, eq_comm]
  have hdet := congrArg Matrix.det hmul
  simp only [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Matrix.det_smul, Matrix.det_one, mul_one, D] at hdet
  have hcancel : r ^ a * (Rmat.det * C₀.det) = r ^ a * r := by
    calc r ^ a * (Rmat.det * C₀.det) = C₀.det * r ^ a * Rmat.det := by ring
      _ = r ^ (a + 1) := hdet
      _ = r ^ a * r := by rw [pow_succ]
  exact Ideal.mem_span_singleton'.mpr ⟨Rmat.det, mul_left_cancel₀ (pow_ne_zero a hr0) hcancel⟩

/-- If `Q` is a nonzero ideal of an integral domain `S` and `Q × S^a ≃ₗ[S] S^b`, then
`b = a + 1`. -/
private theorem eq_add_one_of_prod_fin_equiv {S : Type*} [CommRing S] [IsDomain S]
    {Q : Ideal S} (hQ : Q ≠ ⊥) {a b : ℕ} (e : (Q × (Fin a → S)) ≃ₗ[S] (Fin b → S)) :
    b = a + 1 := by
  let K := FractionRing S
  have hQ_map : Q.map (algebraMap S K) = ⊤ := by
    obtain ⟨q₀, hq₀, hq₀0⟩ := Q.ne_bot_iff.mp hQ
    rw [Ideal.eq_top_iff_one]
    have hq₀K : algebraMap S K q₀ ≠ 0 :=
      (map_ne_zero_iff (algebraMap S K) (IsFractionRing.injective S K)).mpr hq₀0
    have hmem := Ideal.mul_mem_left _ (algebraMap S K q₀)⁻¹
      (Ideal.mem_map_of_mem (algebraMap S K) hq₀)
    rwa [inv_mul_cancel₀ hq₀K] at hmem
  let eQ : (K ⊗[S] Q) ≃ₗ[K] K :=
    (tensorIdealEquiv (S := K) Q).trans
      ((LinearEquiv.ofEq _ _ hQ_map).trans Submodule.topEquiv)
  let eK : (K × (Fin a → K)) ≃ₗ[K] (Fin b → K) :=
    (eQ.symm.prodCongr (TensorProduct.piScalarRight S K K (Fin a)).symm).trans <|
      (TensorProduct.prodRight S K K Q (Fin a → S)).symm.trans <|
        (AlgebraTensorModule.congr (LinearEquiv.refl K K) e).trans
          (TensorProduct.piScalarRight S K K (Fin b))
  have hrank := eK.finrank_eq
  simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun] at hrank
  omega

/-- Product of two finite free modules `S^m × S^a` is isomorphic to `S^(m + a)`. -/
private def prodFinEquivFinAdd (S : Type*) [Semiring S] (m a : ℕ) :
    ((Fin m → S) × (Fin a → S)) ≃ₗ[S] (Fin (m + a) → S) where
  toFun p := Fin.addCases p.1 p.2
  invFun f := (fun i ↦ f (Fin.castAdd a i), fun j ↦ f (Fin.natAdd m j))
  map_add' _ _ := funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp))
  map_smul' _ _ := funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp))
  left_inv _ := Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
  right_inv _ := funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp))

/-- Over a Noetherian local ring `R` and a flat `R`-algebra `S`, if a finite `R`-module `M` has
projective dimension at most `k` and `S ⊗[R] M` is projective over `S`, then `S ⊗[R] M` is stably
free over `S`. -/
private theorem exists_stably_free_of_hasProjectiveDimensionLE {R S : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [CommRing S] [Algebra R S] [Module.Flat R S] (k : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      HasProjectiveDimensionLE (ModuleCat.of R M) k →
      Module.Projective S (S ⊗[R] M) →
      ∃ a b : ℕ, Nonempty (((S ⊗[R] M) × (Fin a → S)) ≃ₗ[S] (Fin b → S)) := by
  induction k with
  | zero =>
    intro M _ _ _ hpd _
    have : Projective (ModuleCat.of R M) := projective_iff_hasProjectiveDimensionLT_one.mpr hpd
    obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' R M
    have : Module.Projective R M := f.moduleProjective_of_projective_of_surjective hf
    have : Module.Free R M := Module.free_of_flat_of_isLocalRing
    let B := Module.Free.chooseBasis R M
    have : Finite (Module.Free.ChooseBasisIndex R M) := Module.Finite.finite_basis B
    let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex R M)
    let eM := B.equivFun.trans
      (LinearEquiv.funCongrLeft R R (Fintype.equivFin (Module.Free.ChooseBasisIndex R M)).symm)
    let eSM := (AlgebraTensorModule.congr (LinearEquiv.refl S S) eM).trans
      (TensorProduct.piScalarRight R S S _)
    let e0 : ((S ⊗[R] M) × (Fin 0 → S)) ≃ₗ[S] (S ⊗[R] M) :=
      { toFun := Prod.fst, invFun := (·, 0), map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ Prod.ext rfl (Subsingleton.elim _ _),
        right_inv := fun _ ↦ rfl }
    exact ⟨0, _, ⟨e0.trans eSM⟩⟩
  | succ k ih =>
    intro M _ _ _ hpd hproj
    obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' R M
    let K := LinearMap.ker f
    have hKpd : HasProjectiveDimensionLE (ModuleCat.of R K) k :=
      (f.hasProjectiveDimensionLE_succ_iff_ker hf k).mp hpd
    let g := AlgebraTensorModule.lTensor S S f
    obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id
      (LinearMap.lTensor_surjective S hf)
    let eSplit : (LinearMap.ker g × (S ⊗[R] M)) ≃ₗ[S] (S ⊗[R] (Fin m → R)) :=
      { toFun := fun p ↦ p.1.1 + s p.2
        invFun := fun z ↦
          (⟨z - s (g z), by
            simp only [LinearMap.mem_ker, map_sub,
              show g (s (g z)) = g z from LinearMap.congr_fun hs (g z), sub_self]⟩, g z)
        map_add' := fun _ _ ↦ by simp [map_add]; abel
        map_smul' := fun _ _ ↦ by simp [map_smul, smul_add]
        left_inv := fun ⟨⟨x, hx⟩, y⟩ ↦ by
          have hgx : g x = 0 := hx
          have hgs : g (s y) = y := LinearMap.congr_fun hs y
          exact Prod.ext (Subtype.ext (by simp [map_add, hgx, hgs])) (by simp [map_add, hgx, hgs])
        right_inv := fun _ ↦ by simp }
    let e₁ : ((S ⊗[R] K) × (S ⊗[R] M)) ≃ₗ[S] (Fin m → S) :=
      ((f.tensorKerEquiv S S).prodCongr (LinearEquiv.refl S _)).trans <|
        eSplit.trans (TensorProduct.piScalarRight R S S (Fin m))
    have hKproj : Module.Projective S (S ⊗[R] K) :=
      Module.Projective.of_split (e₁.toLinearMap.comp (LinearMap.inl S _ _))
        ((LinearMap.fst S _ _).comp e₁.symm.toLinearMap) (by ext x; simp)
    obtain ⟨a, b, ⟨e₂⟩⟩ := ih K hKpd hKproj
    let eAssoc : ((S ⊗[R] M) × ((S ⊗[R] K) × (Fin a → S))) ≃ₗ[S]
        (((S ⊗[R] K) × (S ⊗[R] M)) × (Fin a → S)) :=
      { toFun := fun p ↦ ((p.2.1, p.1), p.2.2), invFun := fun p ↦ (p.1.2, (p.1.1, p.2)),
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    refine ⟨b, m + a, ⟨?_⟩⟩
    exact ((LinearEquiv.refl S _).prodCongr e₂.symm).trans <|
      eAssoc.trans <| (e₁.prodCongr (LinearEquiv.refl S _)).trans (prodFinEquivFinAdd S m a)

/-- Induction step on Krull dimension `≤ d` for the Auslander–Buchsbaum–Nagata theorem. -/
private theorem uniqueFactorizationMonoid_of_ringKrullDim_le (d : ℕ) :
    ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R],
      ringKrullDim R ≤ d → UniqueFactorizationMonoid R := by
  induction d with
  | zero =>
    intro R _ _ hdim
    exact TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (hdim.trans (by norm_num))
  | succ d ih =>
    intro R _ _ hdim
    by_cases hR : IsField R
    · let _ := hR.toField
      infer_instance
    obtain ⟨x, hxm, hx2⟩ :=
      IsConcreteLE.exists_of_lt ((IsLocalRing.maximalIdeal_sq_lt_maximalIdeal R).mpr hR)
    have hx0 : x ≠ 0 := fun h ↦ hx2 (h ▸ zero_mem _)
    have hxprime : Prime x :=
      (Ideal.span_singleton_prime hx0).mp
        (TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq hxm hx2)
    rw [UniqueFactorizationMonoid.iff_localizationAway_of_prime hxprime]
    let S := Localization.Away x
    have : IsDomain S := IsLocalization.Away.isDomain S hxprime.ne_zero
    have : IsNoetherianRing S :=
      IsLocalization.isNoetherianRing (Submonoid.powers x) S inferInstance
    refine UniqueFactorizationMonoid.of_forall_isPrincipal_of_height_eq_one fun Q hQp hQ1 ↦ ?_
    -- Every prime localization `S_P` is regular local of dimension `≤ d`, hence a UFD by `ih`.
    have hUFD_atPrime : ∀ (P : Ideal S) [P.IsPrime],
        UniqueFactorizationMonoid (Localization.AtPrime P) := by
      intro P hPp
      let p := P.comap (algebraMap R S)
      have hxp : x ∉ p := fun h ↦
        hPp.ne_top (P.eq_top_of_isUnit_mem h (IsLocalization.Away.algebraMap_isUnit x))
      have hplt : p < maximalIdeal R :=
        lt_of_le_of_ne (le_maximalIdeal (Ideal.comap_isPrime _ P).ne_top) fun heq ↦
          hxp (heq ▸ hxm)
      have hdimP : ringKrullDim (Localization.AtPrime P) ≤ d := by
        have hstep : p.height + 1 ≤ (maximalIdeal R).height :=
          Ideal.height_add_one_le_of_lt_of_isPrime hplt
        have hle : (p.height : WithBot ℕ∞) + 1 ≤ (d : WithBot ℕ∞) + 1 := by
          calc (p.height : WithBot ℕ∞) + 1
              = ((p.height + 1 : ℕ∞) : WithBot ℕ∞) := rfl
            _ ≤ ((maximalIdeal R).height : WithBot ℕ∞) := WithBot.coe_le_coe.mpr hstep
            _ ≤ ringKrullDim R := Ideal.height_le_ringKrullDim_of_isPrime
            _ ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := hdim
            _ = (d : WithBot ℕ∞) + 1 := by push_cast; rfl
        rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime P)]
        exact ENat.WithBot.add_le_add_one_right_iff.mp hle
      exact ih (Localization.AtPrime P) hdimP
    -- Consequently `Q` is locally free of rank 1 at every maximal ideal, hence projective.
    have hQproj : Module.Projective S Q := by
      have : Module.FinitePresentation S Q := Module.finitePresentation_of_finite S Q
      refine Module.projective_of_localization_maximal fun P hPmax ↦ ?_
      let SP := Localization.AtPrime P
      have : UniqueFactorizationMonoid SP := hUFD_atPrime P
      have hQP_princ : (Q.map (algebraMap S SP)).IsPrincipal ∧ Q.map (algebraMap S SP) ≠ ⊥ := by
        by_cases hle : Q ≤ P
        · have hdisj : Disjoint (P.primeCompl : Set S) Q :=
            Set.disjoint_left.mpr fun a ha haQ ↦ ha (hle haQ)
          have hprime : (Q.map (algebraMap S SP)).IsPrime :=
            IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl SP Q hQp hdisj
          have hh : (Q.map (algebraMap S SP)).height = 1 := by
            rw [IsLocalization.height_map_of_disjoint P.primeCompl Q hdisj, hQ1]
          exact ⟨UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hh,
            Ideal.ne_bot_of_height_eq_one hh⟩
        · obtain ⟨a, haQ, haP⟩ := IsConcreteLE.not_le_iff_exists.mp hle
          have htop : Q.map (algebraMap S SP) = ⊤ :=
            Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ haQ)
              (IsLocalization.map_units SP (⟨a, haP⟩ : P.primeCompl))
          exact ⟨htop ▸ ⟨1, Ideal.span_singleton_one.symm⟩, htop ▸ top_ne_bot⟩
      obtain ⟨⟨g, hg⟩, hne⟩ := hQP_princ
      have hg0 : g ≠ 0 := fun h ↦ hne (by rw [hg, h, Ideal.span_singleton_eq_bot])
      let eLoc : SP ≃ₗ[SP] LocalizedModule P.primeCompl Q :=
        (principalIdealEquivSelf hg0).trans <|
          (LinearEquiv.ofEq _ _ hg.symm).trans <|
            (tensorIdealEquiv (S := SP) Q).symm.trans
              (IsLocalizedModule.isBaseChange P.primeCompl SP
                (LocalizedModule.mkLinearMap P.primeCompl Q)).equiv
      exact Module.Projective.of_equiv eLoc
    -- Pull `Q` back to `I := Q ∩ R`; finite projective dimension over `R` makes `Q` stably free.
    let I := Q.under R
    have hmapI : I.map (algebraMap R S) = Q := IsLocalization.map_under (Submonoid.powers x) S Q
    let eIQ : (S ⊗[R] I) ≃ₗ[S] Q :=
      (tensorIdealEquiv (S := S) I).trans (LinearEquiv.ofEq _ _ hmapI)
    have hSIproj : Module.Projective S (S ⊗[R] I) := Module.Projective.of_equiv eIQ.symm
    have hIpd : HasProjectiveDimensionLE (ModuleCat.of R I) (maximalIdeal R).spanFinrank :=
      TauCeti.IsRegularLocalRing.hasProjectiveDimensionLE_spanFinrank_maximalIdeal (ModuleCat.of R I)
    obtain ⟨a, b, ⟨eStab⟩⟩ :=
      exists_stably_free_of_hasProjectiveDimensionLE (S := S) _ I hIpd hSIproj
    let eQ : (Q × (Fin a → S)) ≃ₗ[S] (Fin b → S) :=
      (eIQ.symm.prodCongr (LinearEquiv.refl S _)).trans eStab
    have hb : b = a + 1 := eq_add_one_of_prod_fin_equiv (Ideal.ne_bot_of_height_eq_one hQ1) eQ
    exact isPrincipal_of_prod_fin_equiv (eQ.trans (LinearEquiv.funCongrLeft S S (finCongr hb).symm))

end AlgebraHelpers

/-- **Auslander–Buchsbaum–Nagata theorem**: every regular local ring (of arbitrary finite Krull
dimension) is a unique factorization domain. -/
theorem uniqueFactorizationMonoid_of_isRegularLocalRing {R : Type u} [CommRing R]
    [IsRegularLocalRing R] : UniqueFactorizationMonoid R :=
  uniqueFactorizationMonoid_of_ringKrullDim_le (maximalIdeal R).spanFinrank R
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).ge

/-- On a smooth integral separated scheme over a field, the reduced complement of any nonempty
affine open subscheme is an effective Cartier divisor. -/
theorem isEffectiveCartier_compl_of_smooth {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [Smooth f] [IsIntegral X] [IsSeparated f]
    {U : X.Opens} (hU : IsAffineOpen U) (hne : Nonempty U) :
    (Scheme.IdealSheafData.vanishingIdeal
      ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl⟩).IsEffectiveCartier := by
  have : TauCeti.AlgebraicGeometry.IsRegular X := TauCeti.AlgebraicGeometry.IsRegular.of_smooth f
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated f
  have hdense : Dense (U : Set X) :=
    U.isOpen.dense ⟨hne.some.1, hne.some.2⟩
  exact X.isEffectiveCartier_vanishingIdeal_compl_of_isAffineOpen hU hdense fun x _ ↦
    uniqueFactorizationMonoid_of_isRegularLocalRing

end Lib.AlgebraicGeometry.AbelianVariety
