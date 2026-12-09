module

public import Lib.HilbertModularForms.Interface.GeometricHMFEngine
public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Basic
import Lib.Adelic.Adeles.Basic
import Lib.BrumerStark.Core.IndexProduct
import Lib.BrumerStark.Core.SmoothedLValues
import Lib.HilbertModularForms.Silliman.AbstractEquivSurj
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity

/-!
# `Sil24` Lifting Theorems (`Thms 8.4 & 8.5`), CFT Weight Admissibility, and Product Assembly

Core lifting theorems following Silliman (2024):
1. `sil24_thm_8_4`: `constAlg : AlgHMF k 𝔫 R^ψ ↠ C_pkChar p k 𝔫 R ψ` for `k ≫ 0` of fixed parity
   `ε` (via `AbstractEquivSurj.exists_surjective_isotypic_restriction_twist`, without inverting `|G|`
   or `2`).
2. `sil24_thm_8_5`: mod-`p` lifting `Γ(ℒ'_k, ⊤) ↠ Γ(𝒬'_k, ⊤)` on `M(N)^{min}` for `k ≫ 0` (via
   `AbstractEquivSurj.exists_subsingleton_cohomology_tensorPow_of_pow_iso_pullback` +
   `TauCeti.AlgebraicGeometry.Scheme.Modules.sections_surjective`).
3. `norm_pos_of_isAdmissibleModulus_of_isCMField` & `isAdmissibleWeight_of_isAdmissibleModulus`:
   CM admissibility gives `N_{F/ℚ}(u) > 0` for all `u ≡ 1 (mod 𝔠)`, yielding `IsAdmissibleWeight`.
4. `algHMF_pi_assemble`: functorial assembly of a finite product family in `AlgHMF k 𝔫 (ι → K)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum MonoidalCategory NumberField TauCeti TauCeti.ClassFieldTheory
  TauCeti.GlobalNumberFields Lib.BrumerStark
open scoped nonZeroDivisors NumberField IsMulCommutative

namespace Lib.HilbertModularForms.Silliman

/-! ### 1. `Sil24 Thms 8.4 & 8.5` -/

section Sil24Thms

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F}

/-- **`Sil24 Thm 8.4` (`thm:equivar-surj`):** for any Noetherian `O`-algebra `R`, parity `ε`, and
character `ψ : NarrowRayClassGroup 𝔫 →* Rˣ`, `constAlg` surjects from the `ψ`-isotypic submodule of
`AlgHMF k 𝔫 R` onto `C_pkChar p k 𝔫 R ψ` for all `k ≫ 0` of parity `ε` (without inverting `|G|` or
`2`). -/
theorem sil24_thm_8_4 {D : AlgHMFData p F P} {𝔫 : (Ideal (𝓞 F))⁰} {ε : Fin 2}
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O]
    [Module.Finite ℤ_[p] O] {ζ : O} {hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫)}
    {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra ℤ_[p] R] [Algebra O R]
    [IsScalarTower ℤ_[p] O R] (G : Sil24Prop82Geom D 𝔫 ε O ζ hζ R)
    (ψ : NarrowRayClassGroup 𝔫 →* Rˣ) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → k % 2 = ε.1 →
      ∀ c ∈ C_pkChar p k 𝔫 R ψ,
        ∃ x : D.AlgHMF k 𝔫 R,
          (∀ a : NarrowRayClassGroup 𝔫,
            D.diamondAlg k 𝔫 R a x = D.mapAlg (Algebra.lmul ℤ_[p] R (ψ a : R)) x) ∧
          D.constAlg k 𝔫 O ζ hζ R x = c := by
  let ψY : NarrowRayClassGroup 𝔫 →* Γ(G.Y, ⊤)ˣ := (Units.map G.eR.toMonoidHom).comp ψ
  obtain ⟨q₀, hq₀⟩ := exists_surjective_isotypic_restriction_twist G.j G.ℒ G.hd G.hℒ ψY G.hm
    G.hres G.ℰ G.𝒬 G.ρℰ G.ρ𝒬 G.φ G.hφ G.hsplit G.eA G.eB G.heA G.heB G.hcomm
  have hstep : ∀ q : ℕ, q₀ ≤ q → ∀ c ∈ C_pkChar p (2 * q + ε.1) 𝔫 R ψ,
      ∃ x : D.AlgHMF (2 * q + ε.1) 𝔫 R,
        (∀ a : NarrowRayClassGroup 𝔫,
          D.diamondAlg (2 * q + ε.1) 𝔫 R a x = D.mapAlg (Algebra.lmul ℤ_[p] R (ψ a : R)) x) ∧
        D.constAlg (2 * q + ε.1) 𝔫 O ζ hζ R x = c := fun q hq c hc ↦ by
    let b : G.B q := (G.eB_cusp q).symm ⟨c, hc.1⟩
    have hb_iso : b ∈ isotypicSubmodule (NarrowRayClassGroup 𝔫) ψY (G.ρB q) := by
      rw [mem_isotypicSubmodule_iff]
      intro g
      obtain ⟨𝔞, rfl⟩ := rayClassMk_surjective (narrowRayModulus 𝔫) g
      apply (G.eB_cusp q).injective
      apply Subtype.ext
      rw [G.eB_diamond q 𝔞 b]
      change diamondCusp 𝔫 𝔞 R (G.eB_cusp q b).1 =
        (G.eB_cusp q (G.eR (ψ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : R) • b)).1
      rw [G.eB_smul q (ψ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : R) b]
      have hcb : (G.eB_cusp q b).1 = c := congrArg Subtype.val ((G.eB_cusp q).apply_symm_apply _)
      rw [Submodule.coe_smul, hcb]
      have hker := (Submodule.mem_iInf _).1 hc.2 𝔞
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero] at hker
      exact hker
    obtain ⟨⟨a, ha_iso⟩, hab⟩ := hq₀ q hq ⟨b, hb_iso⟩
    refine ⟨G.ιA q a, fun g ↦ ?_, ?_⟩
    · have hga := (mem_isotypicSubmodule_iff _ _).mp ha_iso g
      rw [← G.ιA_diamond q g a, hga, ← G.ιA_smul q (ψ g : R) a]
      rfl
    · have hab' : G.res q a = b := congrArg Subtype.val hab
      rw [G.hcompat q a, hab']
      exact congrArg Subtype.val ((G.eB_cusp q).apply_symm_apply ⟨c, hc.1⟩)
  refine ⟨2 * q₀ + ε.1, fun k hk hpar ↦ ?_⟩
  have hkq : 2 * (k / 2) + ε.1 = k := by omega
  exact hkq ▸ hstep (k / 2) (by omega)

/-- **`Sil24 Thm 8.5` (`thm:classic-lift`, mod-`p` case):** on the projective minimal
compactification `Y_N = M(N)^{min}` (zero `M^{tor}` for `g ≥ 2`), the mod-`p` reduction map
`Γ(ℒ'_k, ⊤) → Γ(𝒬'_k, ⊤)` is surjective for all `k ≫ 0`. -/
theorem sil24_thm_8_5 {D : AlgHMFData p F P} (G : AuxFullLevelGeom D) :
    ∃ k_lift : ℕ, ∀ k : ℕ, k_lift ≤ k → Function.Surjective ((G.π_p k).app ⊤) := by
  have hrem (r : Fin G.m_N) : ∃ q₀ : ℕ, ∀ q ≥ q₀,
      Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        ((TauCeti.tensorPow G.ℒ_N q).obj ⊗ (G.ℒ' r.1).obj) 1) :=
    exists_subsingleton_cohomology_tensorPow_of_pow_iso_pullback G.j_N G.ℒ_N G.hd_N G.hℒ_N
      (G.ℒ' r.1).obj
  choose q₀ hq₀ using hrem
  have : Nonempty (Fin G.m_N) := ⟨⟨0, G.hm_N⟩⟩
  refine ⟨G.m_N * Finset.univ.sup' Finset.univ_nonempty q₀, fun k hk ↦ ?_⟩
  let q := k / G.m_N
  let r : Fin G.m_N := ⟨k % G.m_N, Nat.mod_lt k G.hm_N⟩
  have hq : q₀ r ≤ q :=
    (Finset.le_sup' q₀ (Finset.mem_univ r)).trans
      ((Nat.le_div_iff_mul_le G.hm_N).mpr (by simpa [mul_comm] using hk))
  have hqr : G.m_N * q + r.1 = k := Nat.div_add_mod k G.m_N
  have hcoh : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (G.ℒ' k).obj 1) := by
    rw [← hqr]
    exact (AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_congr
      (G.eTwist q r) 1).mpr (hq₀ r q hq)
  obtain ⟨f, hz, hSE⟩ := G.hSE k
  exact TauCeti.AlgebraicGeometry.Scheme.Modules.sections_surjective hSE hcoh

end Sil24Thms

/-! ### 2. CFT weight admissibility from an admissible narrow modulus of a CM extension -/

section CFTAdmissibility

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- If `H / F` is a CM abelian extension of a totally real field `F` with admissible narrow modulus
`narrowRayModulus 𝔠`, then every unit `u ∈ (𝓞 F)ˣ` with `u ≡ 1 (mod 𝔠)` has positive norm
`N_{F/ℚ}(u) > 0`. -/
theorem norm_pos_of_isAdmissibleModulus_of_isCMField {𝔠 : (Ideal (𝓞 F))⁰}
    (hadm : IsAdmissibleModulus F H (narrowRayModulus 𝔠)) (u : (𝓞 F)ˣ)
    (hu : (u : 𝓞 F) - 1 ∈ 𝔠.1) :
    0 < Algebra.norm ℚ ((u : 𝓞 F) : F) := by
  classical
  let 𝔪 := narrowRayModulus 𝔠
  let uF : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom u
  have hfst : (unitsResidueSignHom 𝔪 u).1 = 1 := by
    rw [unitsResidueSignHom_fst]
    apply Units.ext
    change Ideal.Quotient.mk 𝔪.finitePart (u : 𝓞 F) = 1
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk 𝔪.finitePart), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hu
  have hker_unit : residueSignRayClass 𝔪 (unitsResidueSignHom 𝔪 u) = 1 := by
    rw [← MonoidHom.mem_ker, ker_residueSignRayClass]
    exact ⟨u, rfl⟩
  let Sneg : Finset 𝔪.infinitePart := Finset.univ.filter fun w ↦ signHom uF w.1 = -1
  have hsign_prod : (unitsResidueSignHom 𝔪 u).2 = ∏ w ∈ Sneg, (Pi.mulSingle w (-1 : ℤˣ)) := by
    apply funext; intro w
    rw [Finset.prod_apply]
    have hval : (unitsResidueSignHom 𝔪 u).2 w = signHom uF w.1 := by
      rw [unitsResidueSignHom_apply, residueSignHom_snd, modulusSignHom_apply,
        coe_unitsToPrimeToSubgroup]
    rw [hval]
    by_cases hw : w ∈ Sneg
    · rw [Finset.prod_eq_single w (fun w' _ hne ↦ Pi.mulSingle_eq_of_ne hne.symm _)
        (fun h ↦ absurd hw h), Pi.mulSingle_eq_same]
      exact (Finset.mem_filter.mp hw).2
    · rw [Finset.prod_eq_one fun w' hw' ↦
        Pi.mulSingle_eq_of_ne (by rintro rfl; exact hw hw') _]
      have hne : signHom uF w.1 ≠ -1 := fun h ↦ hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩)
      exact (Int.units_eq_one_or (signHom uF w.1)).resolve_right hne
  have hprod_eq : (∏ w ∈ Sneg, rayClassArtinMap 𝔪 hadm
      (rayClassQuotient 𝔪 (IdeleClassGroup.ofCompletion (𝓞 F) F w.1.1 (-1)))) = 1 := by
    rw [← map_prod, ← map_one (rayClassArtinMap 𝔪 hadm)]
    congr 1
    calc ∏ w ∈ Sneg, rayClassQuotient 𝔪 (IdeleClassGroup.ofCompletion (𝓞 F) F w.1.1 (-1))
        = ∏ w ∈ Sneg, residueSignRayClass 𝔪 (1, Pi.mulSingle w (-1)) :=
          Finset.prod_congr rfl fun w _ ↦ rayClassQuotient_ofCompletion_neg_one 𝔪 w
      _ = residueSignRayClass 𝔪 (1, ∏ w ∈ Sneg, Pi.mulSingle w (-1)) := by
          rw [← map_prod]; congr 1
          exact Prod.ext (by simp [Prod.fst_prod]) (by simp [Prod.snd_prod])
      _ = residueSignRayClass 𝔪 (unitsResidueSignHom 𝔪 u) := by
          congr 1; exact Prod.ext hfst.symm hsign_prod.symm
      _ = 1 := hker_unit
  have hpow : cmConjAut F H ^ Sneg.card = 1 := by
    rw [← hprod_eq, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [rayClassArtinMap_rayClassQuotient]
    have hneg : InfinitePlace.Completion.extensionEmbeddingOfIsReal w.1.2
        ((-1 : (w.1.1.Completion)ˣ) : w.1.1.Completion) < 0 := by simp
    exact (ideleClassArtinMap_ofCompletion_of_neg w.1.1 hneg).symm
  have heven : Even Sneg.card := by
    rcases Nat.even_or_odd Sneg.card with he | ⟨k, hk⟩
    · exact he
    · exfalso
      rw [hk, pow_succ, pow_mul, show cmConjAut F H ^ 2 = 1 by
          rw [sq]; exact cmConjAut_mul_self F H, one_pow, one_mul] at hpow
      exact cmConjAut_ne_one F H hpow
  have hnorm_eq : (Algebra.norm ℚ ((u : 𝓞 F) : F) : ℝ) =
      ∏ w : InfinitePlace F, realEmb w ((u : 𝓞 F) : F) := by
    have hC : ((Algebra.norm ℚ ((u : 𝓞 F) : F) : ℚ) : ℂ) =
        ((∏ w : InfinitePlace F, realEmb w ((u : 𝓞 F) : F) : ℝ) : ℂ) := by
      rw [← eq_ratCast (algebraMap ℚ ℂ), Algebra.norm_eq_prod_embeddings ℚ ℂ ((u : 𝓞 F) : F),
        ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ ((u : 𝓞 F) : F))
          (fun σ : F →ₐ[ℚ] ℂ ↦ σ ((u : 𝓞 F) : F)) (fun _ ↦ rfl),
        ← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ : F →+* ℂ ↦ φ ((u : 𝓞 F) : F)),
        Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      have hcard : (Finset.univ.filter fun φ : F →+* ℂ ↦ InfinitePlace.mk φ = w).card = 1 := by
        rw [InfinitePlace.card_filter_mk_eq, IsTotallyReal.mult_eq]
      have hmem : w.embedding ∈ Finset.univ.filter fun φ : F →+* ℂ ↦ InfinitePlace.mk φ = w := by
        simp [InfinitePlace.mk_embedding]
      rw [Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hmem, fun y hy ↦ Finset.card_le_one.mp hcard.le y hy _ hmem⟩,
        Finset.prod_singleton, ← InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal w)]
      rfl
    exact_mod_cast hC
  have hnorm_pos_real : (0 : ℝ) < Algebra.norm ℚ ((u : 𝓞 F) : F) := by
    rw [hnorm_eq]
    have hval (w : InfinitePlace F) :
        realEmb w ((u : 𝓞 F) : F) =
          (if realEmb w ((u : 𝓞 F) : F) < 0 then (-1 : ℝ) else 1) * |realEmb w ((u : 𝓞 F) : F)| := by
      split_ifs with h
      · rw [abs_of_neg h]; ring
      · rw [abs_of_nonneg (not_lt.mp h), one_mul]
    rw [Finset.prod_congr rfl fun w _ ↦ hval w, Finset.prod_mul_distrib]
    have hpos_abs : 0 < ∏ w : InfinitePlace F, |realEmb w ((u : 𝓞 F) : F)| :=
      Finset.prod_pos fun w _ ↦ abs_pos.mpr ((map_ne_zero _).mpr uF.ne_zero)
    have hsign_eq : (∏ w : InfinitePlace F, if realEmb w ((u : 𝓞 F) : F) < 0 then (-1 : ℝ) else 1) =
        (-1 : ℝ) ^ Sneg.card := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      congr 1
      have hinf_mem (w : InfinitePlace F) : ⟨w, IsTotallyReal.isReal w⟩ ∈ 𝔪.infinitePart :=
        mem_narrowModulus_infinitePart ⟨w, IsTotallyReal.isReal w⟩
      refine Finset.card_bij (fun w _ ↦ ⟨⟨w, IsTotallyReal.isReal w⟩, hinf_mem w⟩)
        (fun w hw ↦ ?_) (fun w₁ _ w₂ _ h ↦ congrArg (fun x : 𝔪.infinitePart ↦ x.1.1) h)
        (fun w hw ↦ ⟨w.1.1, ?_, Subtype.ext (Subtype.ext rfl)⟩)
      · rw [Finset.mem_filter] at hw ⊢
        exact ⟨Finset.mem_univ _, (signHom_apply_eq_neg_one_iff uF ⟨w, IsTotallyReal.isReal w⟩).mpr hw.2⟩
      · rw [Finset.mem_filter] at hw ⊢
        exact ⟨Finset.mem_univ _, (signHom_apply_eq_neg_one_iff uF w.1).mp hw.2⟩
    rw [hsign_eq, heven.neg_one_pow, one_mul]
    exact hpos_abs
  exact_mod_cast hnorm_pos_real

theorem isAdmissibleWeight_of_isAdmissibleModulus (p k : ℕ) {𝔫 𝔠 : (Ideal (𝓞 F))⁰}
    (hadm : IsAdmissibleModulus F H (narrowRayModulus 𝔠)) (hdiv : 𝔠.1 ∣ (pPartIdeal p 𝔫).1)
    (B : Type) [AddCommGroup B] :
    IsAdmissibleWeight p k 𝔫 B :=
  Or.inr (Or.inr fun u hu ↦
    norm_pos_of_isAdmissibleModulus_of_isCMField hadm u (Ideal.le_of_dvd hdiv hu))

end CFTAdmissibility

/-! ### 3. Functorial finite-product assembly in `AlgHMF` -/

section ProductAssembly

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F}

/-- Assembles a finite family `x : ι → D.AlgHMF k 𝔫 K` into a single element of
`D.AlgHMF k 𝔫 (ι → K)` matching `qexpAlg`, `diamondAlg`, and `constAlg` coordinatewise. -/
theorem algHMF_pi_assemble (D : AlgHMFData p F P) {k : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O]
    [Module.Finite ℤ_[p] O] {ζ : O} (hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫))
    {K : Type} [CommRing K] [Algebra ℤ_[p] K] [Algebra O K] [IsScalarTower ℤ_[p] O K]
    {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → D.AlgHMF k 𝔫 K) :
    ∃ X : D.AlgHMF k 𝔫 (ι → K),
      (∀ i 𝔪, (D.qexpAlg k 𝔫 (ι → K) X).1 𝔪 i = (D.qexpAlg k 𝔫 K (x i)).1 𝔪) ∧
      (∀ i c, (D.qexpAlg k 𝔫 (ι → K) X).2 c i = (D.qexpAlg k 𝔫 K (x i)).2 c) ∧
      (∀ (a : NarrowRayClassGroup 𝔫) (ψ : ι → NarrowRayClassGroup 𝔫 →* Kˣ),
        (∀ i, D.diamondAlg k 𝔫 K a (x i) = D.mapAlg (Algebra.lmul ℤ_[p] K (ψ i a : K)) (x i)) →
        D.diamondAlg k 𝔫 (ι → K) a X =
          D.mapAlg (Algebra.lmul ℤ_[p] (ι → K) (fun i ↦ (ψ i a : K))) X) ∧
      (∀ i g, D.constAlg k 𝔫 O ζ hζ (ι → K) X g i = D.constAlg k 𝔫 O ζ hζ K (x i) g) := by
  let singleO (i : ι) : K →ₗ[O] (ι → K) := LinearMap.single O (fun _ : ι ↦ K) i
  let singleZ (i : ι) : K →ₗ[ℤ_[p]] (ι → K) := (singleO i).restrictScalars ℤ_[p]
  let X : D.AlgHMF k 𝔫 (ι → K) := ∑ i : ι, D.mapAlg (singleZ i) (x i)
  refine ⟨X, fun i 𝔪 ↦ ?_, fun i c ↦ ?_, fun a ψ hψ ↦ ?_, fun i g ↦ ?_⟩
  · simp only [X, map_sum, D.qexpAlg_mapAlg, Prod.fst_sum, Finset.sum_apply, qExpPush,
      LinearMap.coe_mk, AddHom.coe_mk, singleZ, singleO, LinearMap.coe_restrictScalars,
      LinearMap.single_apply]
    simp [Pi.single_apply]
  · simp only [X, map_sum, D.qexpAlg_mapAlg, Prod.snd_sum, Finset.sum_apply, qExpPush,
      LinearMap.coe_mk, AddHom.coe_mk, singleZ, singleO, LinearMap.coe_restrictScalars,
      LinearMap.single_apply]
    simp [Pi.single_apply]
  · simp only [X, map_sum, ← D.mapAlg_diamondAlg, hψ, ← LinearMap.comp_apply, ← D.mapAlg_comp]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (fun f ↦ D.mapAlg f (x i)) ?_
    apply LinearMap.ext; intro y; funext j
    change Pi.single (M := fun _ : ι ↦ K) i ((ψ i a : K) * y) j =
      (ψ j a : K) * Pi.single (M := fun _ : ι ↦ K) i y j
    by_cases h : j = i <;> simp [h]
  · simp only [X, map_sum, Finset.sum_apply, singleZ, D.constAlg_mapAlg hζ]
    simp [singleO, Pi.single_apply]

end ProductAssembly

end Lib.HilbertModularForms.Silliman
