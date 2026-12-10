module

public import Lib.HilbertModularForms.Geometry.DelignePappas.LocalDecomp
import Lib.HilbertModularForms.Geometry.DelignePappas.LocalSplitting
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Unramified Eisenstein Splitting of `𝓞_F ⊗ ℤ_p`

Over a sufficiently large finite unramified extension `W / ℤ_[p]` (splitting all residue fields
`κ(𝔭)` for `𝔭 ∣ p`), `W ⊗[ℤ] 𝓞 F` decomposes as a finite product of monogenic Eisenstein algebras
`AdjoinRoot E_i` whose degrees sum to `[F : ℚ]`.
-/

@[expose] public section

noncomputable section

open TensorProduct IsDedekindDomain NumberField ValuativeRel IsLocalRing Polynomial TauCeti
open scoped NumberField IntermediateField

namespace Lib.HilbertModularForms.Geometry.DelignePappas

private lemma ringHom_eq_of_isHausdorff_padicInt {p : ℕ} [Fact p.Prime] {A : Type*}
    [CommRing A] (I : Ideal A) (hp : (p : A) ∈ I) [IsHausdorff I A] (f g : ℤ_[p] →+* A) :
    f = g := by
  ext z
  refine (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n ↦ ?_
  rw [SModEq.sub_mem]
  let r : ℤ := (PadicInt.toZModPow n z).cast
  have hmem : z - (r : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_intCast, ZMod.intCast_cast,
      ZMod.cast_id, sub_self]
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hmem
  have hsub : f z - g z = (p : A) ^ n * (f w - g w) := by
    have hz : z = (r : ℤ_[p]) + (p : ℤ_[p]) ^ n * w := eq_add_of_sub_eq' hw
    rw [hz, map_add, map_add, map_intCast, map_intCast, map_mul, map_mul, map_pow, map_pow,
      map_natCast, map_natCast]
    ring
  rw [hsub]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hp n) trivial

private lemma exists_coeff_zero_ne_zero_aeval_eq_zero {R A : Type*} [CommRing R] [IsDomain R]
    [CommRing A] [IsDomain A] [Algebra R A] {b : A} (hb : b ≠ 0) {P : R[X]}
    (hP0 : P ≠ 0) (hP : aeval b P = 0) : ∃ Q : R[X], Q.coeff 0 ≠ 0 ∧ aeval b Q = 0 := by
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    by_cases hc : P.coeff 0 = 0
    · have hPX : P = X * P.divX := by simpa [hc] using (Polynomial.X_mul_divX_add P).symm
      have hdiv0 : P.divX ≠ 0 := fun h ↦ hP0 (by simpa [h] using hPX)
      have hlt : P.divX.natDegree < n := by
        rw [← hn]
        conv_rhs => rw [hPX]
        rw [Polynomial.natDegree_X_mul hdiv0]
        omega
      have hdiv_aeval : aeval b P.divX = 0 := by
        have hmul : b * aeval b P.divX = 0 := by
          calc
            b * aeval b P.divX = aeval b (X * P.divX) := by simp
            _ = aeval b P := by rw [← hPX]
            _ = 0 := hP
        exact (mul_eq_zero.mp hmul).resolve_left hb
      exact ih _ hlt hdiv0 hdiv_aeval rfl
    · exact ⟨P, hc, hP⟩

private lemma finite_fractionRing_of_finite {R A K L : Type*} [CommRing R] [IsDomain R]
    [CommRing A] [IsDomain A] [Field K] [Field L]
    [Algebra R A] [Algebra R K] [IsFractionRing R K] [Algebra A L] [IsFractionRing A L]
    [Algebra R L] [Algebra K L] [IsScalarTower R A L] [IsScalarTower R K L]
    [Module.Finite R A] : Module.Finite K L := by
  have : IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors R)) L :=
    { map_units := by
        rintro ⟨_, r, hr, rfl⟩
        refine IsUnit.mk0 _ ?_
        rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R K L]
        rw [ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K L),
          map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R K)]
        exact nonZeroDivisors.ne_zero hr
      surj := fun x ↦ by
        obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
        have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
        obtain ⟨P, hPmonic, hP0⟩ := Algebra.IsIntegral.isIntegral (R := R) b
        obtain ⟨Q, hQc0, hQ0⟩ := exists_coeff_zero_ne_zero_aeval_eq_zero hb0 hPmonic.ne_zero
          (by rw [aeval_def, hP0])
        have hev := congrArg (aeval b) (X_mul_divX_add Q)
        simp only [map_add, map_mul, aeval_X, aeval_C, hQ0] at hev
        have hmul : b * (-aeval b Q.divX) = algebraMap R A (Q.coeff 0) := by linear_combination -hev
        refine ⟨⟨a * (-aeval b Q.divX), ⟨algebraMap R A (Q.coeff 0), Q.coeff 0,
          mem_nonZeroDivisors_of_ne_zero hQc0, rfl⟩⟩, ?_⟩
        change algebraMap A L a / algebraMap A L b *
            algebraMap A L (algebraMap R A (Q.coeff 0)) =
          algebraMap A L (a * (-aeval b Q.divX))
        have hbL : algebraMap A L b ≠ 0 := by
          simpa only [map_zero] using (FaithfulSMul.algebraMap_injective A L).ne hb0
        rw [div_eq_mul_inv, ← hmul, map_mul, mul_assoc, inv_mul_cancel_left₀ hbL, ← map_mul]
      exists_of_eq := fun {x y} h ↦ ⟨1, by simpa using FaithfulSMul.algebraMap_injective A L h⟩ }
  exact .of_isLocalization R A (nonZeroDivisors R)

/-- Over a sufficiently large finite unramified extension `W / ℤ_[p]`, `W ⊗[ℤ] 𝓞 F` splits as a
finite product of monogenic Eisenstein algebras `AdjoinRoot E_i`. -/
theorem exists_unramified_eisenstein_splitting (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] :
    ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsLocalRing W)
      (_ : IsDiscreteValuationRing W) (_ : Algebra ℤ_[p] W) (_ : Algebra.Etale ℤ_[p] W)
      (_ : Module.FaithfullyFlat ℤ_[p] W) (ι : Type) (_ : Fintype ι)
      (E : ι → EisensteinDatum W (IsLocalRing.maximalIdeal W)),
      Nonempty ((W ⊗[ℤ] 𝓞 F) ≃ₐ[W] ∀ i : ι, AdjoinRoot (E i).poly) ∧
      (∑ i : ι, (E i).poly.natDegree) = Module.finrank ℚ F := by
  classical
  have : Finite (PrimesAbove F p) := finite_primesAbove F p
  let : Fintype (PrimesAbove F p) := Fintype.ofFinite _
  obtain ⟨e, he⟩ := exists_localDecompEquiv F p
  let pZ := intPrimeSpectrum p
  let (v : PrimesAbove F p) : Algebra ℤ_[p] (v.1.adicCompletionIntegers F) :=
    have : v.1.asIdeal.LiesOver pZ.asIdeal := liesOver_intPrimeSpectrum v.2
    ((HeightOneSpectrum.adicCompletionIntegersExtension ℚ F pZ v.1).comp
      (padicIntEquivCompletion p).toRingHom).toAlgebra
  let (v : PrimesAbove F p) : Algebra ℚ_[p] (v.1.adicCompletion F) :=
    have : v.1.asIdeal.LiesOver pZ.asIdeal := liesOver_intPrimeSpectrum v.2
    let eQ : ℚ_[p] ≃+* pZ.adicCompletion ℚ :=
      IsFractionRing.ringEquivOfRingEquiv (padicIntEquivCompletion p)
    ((HeightOneSpectrum.adicCompletionExtension ℚ F pZ v.1).comp eQ.toRingHom).toAlgebra
  let eₐ : (ℤ_[p] ⊗[ℤ] 𝓞 F) ≃ₐ[ℤ_[p]] ∀ v : PrimesAbove F p, v.1.adicCompletionIntegers F :=
    AlgEquiv.ofRingEquiv (f := e) fun z ↦ by
      funext v
      have hp : (p : v.1.adicCompletionIntegers F) ∈
          IsLocalRing.maximalIdeal (v.1.adicCompletionIntegers F) := by
        have h1 : (p : 𝓞 F) ∈ v.1.asIdeal := v.2
        rw [← v.1.under_maximalIdeal_adicCompletionIntegers (K := F), Ideal.under_def,
          Ideal.mem_comap] at h1
        simpa using h1
      let f₁ : ℤ_[p] →+* v.1.adicCompletionIntegers F :=
        (Pi.evalRingHom _ v).comp (e.toRingHom.comp
          (Algebra.TensorProduct.includeLeftRingHom : ℤ_[p] →+* ℤ_[p] ⊗[ℤ] 𝓞 F))
      have hfg := ringHom_eq_of_isHausdorff_padicInt _ hp f₁
        (algebraMap ℤ_[p] (v.1.adicCompletionIntegers F))
      exact congrArg (fun φ : ℤ_[p] →+* v.1.adicCompletionIntegers F ↦ φ z) hfg
  have hfin_prod : Module.Finite ℤ_[p] (∀ v : PrimesAbove F p, v.1.adicCompletionIntegers F) :=
    Module.Finite.equiv eₐ.toLinearEquiv
  have hfin_v (v : PrimesAbove F p) : Module.Finite ℤ_[p] (v.1.adicCompletionIntegers F) :=
    Module.Finite.of_surjective
      (LinearMap.proj (R := ℤ_[p]) (φ := fun w : PrimesAbove F p ↦ w.1.adicCompletionIntegers F) v)
      (Function.surjective_eval v)
  let (v : PrimesAbove F p) : Algebra ℤ_[p] (v.1.adicCompletion F) :=
    Algebra.compHom _ (algebraMap ℤ_[p] ℚ_[p])
  have (v : PrimesAbove F p) : IsScalarTower ℤ_[p] ℚ_[p] (v.1.adicCompletion F) :=
    .of_algebraMap_eq fun _ ↦ rfl
  have (v : PrimesAbove F p) :
      IsScalarTower ℤ_[p] (v.1.adicCompletionIntegers F) (v.1.adicCompletion F) :=
    .of_algebraMap_eq fun z ↦ by
      have : v.1.asIdeal.LiesOver pZ.asIdeal := liesOver_intPrimeSpectrum v.2
      symm
      change ((HeightOneSpectrum.adicCompletionIntegersExtension ℚ F pZ v.1
        (padicIntEquivCompletion p z) : v.1.adicCompletionIntegers F) : v.1.adicCompletion F) =
        HeightOneSpectrum.adicCompletionExtension ℚ F pZ v.1
          (IsFractionRing.ringEquivOfRingEquiv (padicIntEquivCompletion p)
            (algebraMap ℤ_[p] ℚ_[p] z))
      rw [HeightOneSpectrum.coe_adicCompletionIntegersExtension,
        IsFractionRing.ringEquivOfRingEquiv_algebraMap]
      rfl
  have hfin_K (v : PrimesAbove F p) : Module.Finite ℚ_[p] (v.1.adicCompletion F) :=
    finite_fractionRing_of_finite (R := ℤ_[p]) (A := v.1.adicCompletionIntegers F)
      (K := ℚ_[p]) (L := v.1.adicCompletion F)
  let (v : PrimesAbove F p) : ValuativeRel (v.1.adicCompletion F) :=
    TauCeti.algebraicExtensionValuativeRel ℚ_[p] (v.1.adicCompletion F)
  let (v : PrimesAbove F p) : TopologicalSpace (v.1.adicCompletion F) :=
    TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] (v.1.adicCompletion F)
  have (v : PrimesAbove F p) : IsNonarchimedeanLocalField (v.1.adicCompletion F) :=
    TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] (v.1.adicCompletion F)
  have (v : PrimesAbove F p) : ValuativeExtension ℚ_[p] (v.1.adicCompletion F) :=
    TauCeti.algebraicExtension_valuativeExtension ℚ_[p] (v.1.adicCompletion F)
  let e_base : ℤ_[p] ≃+* 𝒪[ℚ_[p]] := (Padic.integerRingEquiv p).symm
  let : Algebra ℤ_[p] 𝒪[ℚ_[p]] := e_base.toRingHom.toAlgebra
  have hv_int_eq (v : PrimesAbove F p) :
      𝒪[v.1.adicCompletion F] = (v.1.adicCompletionIntegers F).toSubring := by
    rw [TauCeti.integerRing_eq_integralClosure ℚ_[p] (v.1.adicCompletion F)]
    ext x
    rw [Subalgebra.mem_toSubring, ValuationSubring.mem_toSubring, mem_integralClosure_iff]
    constructor
    · intro hx
      have hx' : IsIntegral ℤ_[p] x := by
        obtain ⟨P, hPm, hP0⟩ := hx
        refine ⟨P.map e_base.symm.toRingHom, hPm.map _, ?_⟩
        rw [Polynomial.eval₂_map]
        convert hP0 using 2
        refine RingHom.ext fun z ↦ ?_
        simp only [RingHom.comp_apply]
        rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p],
          IsScalarTower.algebraMap_apply 𝒪[ℚ_[p]] ℚ_[p]]
        exact congrArg (algebraMap ℚ_[p] (v.1.adicCompletion F))
          (Padic.coe_integerRingEquiv_apply p z)
      have hx'' : IsIntegral (v.1.adicCompletionIntegers F) x := hx'.tower_top
      obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff
        (R := v.1.adicCompletionIntegers F) (K := v.1.adicCompletion F)).mp hx''
      exact y.2
    · intro hx
      let y : v.1.adicCompletionIntegers F := ⟨x, hx⟩
      obtain ⟨P, hPm, hP0⟩ := Algebra.IsIntegral.isIntegral (R := ℤ_[p]) y
      refine ⟨P.map e_base.toRingHom, hPm.map _, ?_⟩
      have hsub := congrArg (algebraMap (v.1.adicCompletionIntegers F) (v.1.adicCompletion F)) hP0
      rw [map_zero, Polynomial.hom_eval₂] at hsub
      rw [Polynomial.eval₂_map]
      convert hsub using 2
      · refine RingHom.ext fun z ↦ ?_
        simp only [RingHom.comp_apply, IsScalarTower.algebraMap_apply 𝒪[ℚ_[p]] ℚ_[p]
          (v.1.adicCompletion F)]
        rw [← IsScalarTower.algebraMap_apply ℤ_[p] (v.1.adicCompletionIntegers F)
          (v.1.adicCompletion F),
          IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (v.1.adicCompletion F)]
        exact congrArg (algebraMap ℚ_[p] (v.1.adicCompletion F))
          (Padic.coe_integerRingEquiv_symm_apply p z)
      · rfl
  let e_int (v : PrimesAbove F p) : 𝒪[v.1.adicCompletion F] ≃+* v.1.adicCompletionIntegers F :=
    RingEquiv.subringCongr (hv_int_eq v)
  let d : ℕ :=
    Finset.univ.lcm fun v : PrimesAbove F p ↦ TauCeti.inertiaDegree ℚ_[p] (v.1.adicCompletion F)
  have hd0 : d ≠ 0 := by
    rw [Finset.lcm_ne_zero_iff]; intro v _; exact TauCeti.inertiaDegree_pos.ne'
  let Ω := AlgebraicClosure ℚ_[p]
  let M := TauCeti.unramifiedExtension ℚ_[p] Ω d
  let := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] Ω M
  let := TauCeti.finiteIntermediateFieldTopology ℚ_[p] Ω M
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p] Ω M
  have := TauCeti.finiteIntermediateField_valuativeExtension ℚ_[p] Ω M
  have : TauCeti.IsUnramified ℚ_[p] M := TauCeti.isUnramified_unramifiedExtension
  let W := 𝒪[M]
  let : Algebra ℤ_[p] W := Algebra.compHom W e_base.toRingHom
  have : IsScalarTower ℤ_[p] 𝒪[ℚ_[p]] W := .of_algebraMap_eq fun _ ↦ rfl
  have hEt_base : Algebra.Etale ℤ_[p] 𝒪[ℚ_[p]] :=
    Algebra.Etale.of_equiv (AlgEquiv.ofRingEquiv (f := e_base) fun _ ↦ rfl)
  have hEt_M : Algebra.Etale 𝒪[ℚ_[p]] W := (TauCeti.isUnramified_iff_etale ℚ_[p] M).1 inferInstance
  have hEt : Algebra.Etale ℤ_[p] W := Algebra.Etale.comp ℤ_[p] 𝒪[ℚ_[p]] W
  have hFF_base : Module.FaithfullyFlat ℤ_[p] 𝒪[ℚ_[p]] :=
    Module.FaithfullyFlat.of_linearEquiv (R := ℤ_[p]) (M := ℤ_[p]) (N := 𝒪[ℚ_[p]])
      (AlgEquiv.ofRingEquiv (f := e_base) fun _ ↦ rfl).symm.toLinearEquiv
  have hFF_M : Module.FaithfullyFlat 𝒪[ℚ_[p]] W := by
    refine ⟨fun m hm htop ↦ ?_⟩
    let b := Module.Free.chooseBasis 𝒪[ℚ_[p]] W
    have hne : (b.repr 1).support.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty, ne_eq, Finsupp.support_eq_empty]
      exact (b.repr.map_ne_zero_iff).mpr one_ne_zero
    obtain ⟨i₀, _⟩ := hne
    have hmem : b i₀ ∈ m • (⊤ : Submodule 𝒪[ℚ_[p]] W) := by rw [htop]; exact Submodule.mem_top
    have hle : m • (⊤ : Submodule 𝒪[ℚ_[p]] W) ≤
        Submodule.comap ((Finsupp.lapply i₀).comp b.repr.toLinearMap) m :=
      Submodule.smul_le.mpr fun r hr x _ ↦ by
        simp only [Submodule.mem_comap, LinearMap.coe_comp, Function.comp_apply,
          LinearEquiv.coe_coe, Finsupp.lapply_apply, map_smul, smul_eq_mul]
        exact m.mul_mem_right _ hr
    have h1 : (1 : 𝒪[ℚ_[p]]) ∈ m := by simpa using hle hmem
    exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr h1)
  have hFF : Module.FaithfullyFlat ℤ_[p] W := Module.FaithfullyFlat.trans ℤ_[p] 𝒪[ℚ_[p]] W
  have hsplit_v (v : PrimesAbove F p) := exists_splitting_for_prime hd0 M rfl (v.1.adicCompletion F)
    (Finset.dvd_lcm (Finset.mem_univ v))
  choose I_v _ E_v hΨ_v hdeg_v using hsplit_v
  let ι := Σ v : PrimesAbove F p, I_v v
  let E : ι → EisensteinDatum W (IsLocalRing.maximalIdeal W) := fun ⟨v, i⟩ ↦ E_v v i
  have hcompat (v : PrimesAbove F p) (x : 𝒪[ℚ_[p]]) :
      e_int v (algebraMap 𝒪[ℚ_[p]] 𝒪[v.1.adicCompletion F] x) =
        algebraMap ℤ_[p] (v.1.adicCompletionIntegers F) (e_base.symm x) := by
    apply Subtype.ext
    change (algebraMap 𝒪[ℚ_[p]] 𝒪[v.1.adicCompletion F] x : v.1.adicCompletion F) =
      algebraMap (v.1.adicCompletionIntegers F) (v.1.adicCompletion F)
        (algebraMap ℤ_[p] (v.1.adicCompletionIntegers F) (e_base.symm x))
    rw [Valuation.HasExtension.val_algebraMap,
      ← IsScalarTower.algebraMap_apply ℤ_[p] (v.1.adicCompletionIntegers F) (v.1.adicCompletion F),
      IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (v.1.adicCompletion F)]
    exact congrArg (algebraMap ℚ_[p] (v.1.adicCompletion F))
      (Padic.coe_integerRingEquiv_apply p x).symm
  have hcomm_v (v : PrimesAbove F p) :
      (𝒪[M] ⊗[ℤ_[p]] v.1.adicCompletionIntegers F) ≃ₐ[W]
        (𝒪[M] ⊗[𝒪[ℚ_[p]]] 𝒪[v.1.adicCompletion F]) := by
    let toF : (𝒪[M] ⊗[ℤ_[p]] v.1.adicCompletionIntegers F) →ₐ[W]
        (𝒪[M] ⊗[𝒪[ℚ_[p]]] 𝒪[v.1.adicCompletion F]) :=
      Algebra.TensorProduct.lift (Algebra.ofId W _)
        { __ := (Algebra.TensorProduct.includeRight (R := 𝒪[ℚ_[p]]) (A := W)
            (B := 𝒪[v.1.adicCompletion F])).toRingHom.comp (e_int v).symm.toRingHom
          commutes' z := by
            have hz := hcompat v (e_base z)
            rw [e_base.symm_apply_apply] at hz
            change Algebra.TensorProduct.includeRight
                ((e_int v).symm (algebraMap ℤ_[p] (v.1.adicCompletionIntegers F) z)) =
              algebraMap ℤ_[p] (W ⊗[𝒪[ℚ_[p]]] _) z
            rw [← hz, (e_int v).symm_apply_apply]
            change 1 ⊗ₜ[𝒪[ℚ_[p]]] algebraMap 𝒪[ℚ_[p]] _ (e_base z) =
              algebraMap ℤ_[p] (W ⊗[𝒪[ℚ_[p]]] _) z
            have hz2 : algebraMap ℤ_[p] (W ⊗[𝒪[ℚ_[p]]] 𝒪[v.1.adicCompletion F]) z =
                algebraMap 𝒪[ℚ_[p]] (W ⊗[𝒪[ℚ_[p]]] 𝒪[v.1.adicCompletion F]) (e_base z) := by
              rw [IsScalarTower.algebraMap_apply ℤ_[p] 𝒪[ℚ_[p]]]; rfl
            rw [hz2, Algebra.TensorProduct.algebraMap_apply,
              ← mul_one (algebraMap 𝒪[ℚ_[p]] W (e_base z)),
              ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one] }
        (fun _ _ ↦ mul_comm _ _)
    let invF : (𝒪[M] ⊗[𝒪[ℚ_[p]]] 𝒪[v.1.adicCompletion F]) →ₐ[W]
        (𝒪[M] ⊗[ℤ_[p]] v.1.adicCompletionIntegers F) :=
      Algebra.TensorProduct.lift (Algebra.ofId W _)
        { __ := (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := W)
            (B := v.1.adicCompletionIntegers F)).toRingHom.comp (e_int v).toRingHom
          commutes' x := by
            change 1 ⊗ₜ[ℤ_[p]] ((e_int v) (algebraMap 𝒪[ℚ_[p]] _ x)) =
              algebraMap 𝒪[ℚ_[p]] (W ⊗[ℤ_[p]] _) x
            rw [hcompat v x]
            have hx : algebraMap 𝒪[ℚ_[p]] (W ⊗[ℤ_[p]] v.1.adicCompletionIntegers F) x =
                algebraMap ℤ_[p] (W ⊗[ℤ_[p]] v.1.adicCompletionIntegers F) (e_base.symm x) := by
              rw [IsScalarTower.algebraMap_apply ℤ_[p] 𝒪[ℚ_[p]]]
              congr 1; exact (e_base.apply_symm_apply x).symm
            rw [hx, Algebra.TensorProduct.algebraMap_apply,
              ← mul_one (algebraMap ℤ_[p] W (e_base.symm x)),
              ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one] }
        (fun _ _ ↦ mul_comm _ _)
    exact AlgEquiv.ofAlgHom toF invF
      (by apply Algebra.TensorProduct.ext <;> ext; simp [toF, invF])
      (by apply Algebra.TensorProduct.ext <;> ext; simp [toF, invF])
  let piRight := tensorPiRightEquiv (R := ℤ_[p]) (W := W)
    (fun v : PrimesAbove F p ↦ v.1.adicCompletionIntegers F)
  let sigmaCurryAlg : (∀ v : PrimesAbove F p, ∀ i : I_v v, AdjoinRoot (E_v v i).poly) ≃ₐ[W]
      (∀ x : ι, AdjoinRoot (E x).poly) :=
    { toFun := fun f x ↦ f x.1 x.2
      invFun := fun g v i ↦ g ⟨v, i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  let equiv_main : (W ⊗[ℤ] 𝓞 F) ≃ₐ[W] ∀ p : ι, AdjoinRoot (E p).poly :=
    (Algebra.TensorProduct.cancelBaseChange ℤ ℤ_[p] W W (𝓞 F)).symm.trans <|
      (Algebra.TensorProduct.congr AlgEquiv.refl eₐ).trans <|
        piRight.trans <|
          (AlgEquiv.piCongrRight fun v ↦
            (hcomm_v v).trans (Classical.choice (hΨ_v v))).trans sigmaCurryAlg
  refine ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hEt, hFF,
    ι, inferInstance, E, ⟨equiv_main⟩, ?_⟩
  have hsum_v : ∑ i : ι, (E i).poly.natDegree =
      ∑ v : PrimesAbove F p, Module.finrank ℚ_[p] (v.1.adicCompletion F) := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun v _ ↦ hdeg_v v
  have : RingHomInvPair e_base.symm.toRingHom e_base.toRingHom :=
    ⟨RingHom.ext fun x ↦ RingEquiv.apply_symm_apply e_base x,
      RingHom.ext fun x ↦ RingEquiv.symm_apply_apply e_base x⟩
  have : RingHomInvPair e_base.toRingHom e_base.symm.toRingHom :=
    ⟨RingHom.ext fun x ↦ RingEquiv.symm_apply_apply e_base x,
      RingHom.ext fun x ↦ RingEquiv.apply_symm_apply e_base x⟩
  have hrank_v (v : PrimesAbove F p) :
      Module.finrank ℚ_[p] (v.1.adicCompletion F) =
        Module.finrank ℤ_[p] (v.1.adicCompletionIntegers F) := by
    rw [← TauCeti.finrank_integerRing ℚ_[p] (v.1.adicCompletion F)]
    exact Algebra.finrank_eq_of_equiv_equiv e_base.symm (e_int v)
      (RingHom.ext fun x ↦ (hcompat v x).symm)
  have (v : PrimesAbove F p) : Module.Free ℤ_[p] (v.1.adicCompletionIntegers F) := by
    have e_lin : 𝒪[v.1.adicCompletion F] ≃ₛₗ[e_base.symm.toRingHom]
        v.1.adicCompletionIntegers F :=
      { __ := e_int v
        map_smul' r x := by
          simp only [Algebra.smul_def, map_mul, RingEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe,
            RingEquiv.coe_toEquiv]
          congr 1; exact hcompat v r }
    exact Module.Free.of_equiv e_lin
  have hsum_pi : (∑ v : PrimesAbove F p, Module.finrank ℤ_[p] (v.1.adicCompletionIntegers F)) =
      Module.finrank ℤ_[p] (∀ v : PrimesAbove F p, v.1.adicCompletionIntegers F) :=
    (Module.finrank_pi_fintype ℤ_[p]).symm
  rw [hsum_v]
  simp_rw [hrank_v]
  rw [hsum_pi, ← eₐ.toLinearEquiv.finrank_eq]
  let b := Module.Free.chooseBasis ℤ (𝓞 F)
  have hfin_tens : Module.finrank ℤ_[p] (ℤ_[p] ⊗[ℤ] 𝓞 F) = Module.finrank ℤ (𝓞 F) := by
    rw [Module.finrank_eq_card_basis (b.baseChange ℤ_[p]), Module.finrank_eq_card_basis b]
  rw [hfin_tens, NumberField.RingOfIntegers.rank]

end Lib.HilbertModularForms.Geometry.DelignePappas
