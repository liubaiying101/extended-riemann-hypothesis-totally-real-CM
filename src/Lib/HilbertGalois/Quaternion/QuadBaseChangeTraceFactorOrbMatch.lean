module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorClassRel
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorFiber
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorLocalGlobal
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorLocalVanish
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorProj
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorTwistedInv
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceTestFn
import Lib.HilbertGalois.Quaternion.QuadTwistedNormClass
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Per-norm-class base-to-twisted orbital matching

* `isTwistedRegularTIE_of_ne_zero`: nonvanishing of `quadTwistedEllOrbitalTerm` forces `IsTwistedRegularTIE`.
* `arch_factor_eq_twisted_rep`: archimedean factor invariance between `c''.out.out` and `c.out`.
* `baseOrbAt_norm_eq_twisted`: matches `baseOrbAt` at `c''` over `quadNormClassMap F d 𝔫 ⟨c, hc⟩`
  with `quadTwistedEllOrbitalTerm F d k 𝔫 φ_F₀ c`, cancelling `2^{qbcWordAddCount L}`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

section OrbitalClassMatch

private lemma list_map_mul_left {ι : Type*} (xs : List ι) (a : ℂ) (f : ι → ℂ) :
    a * (xs.map f).sum = (xs.map fun i ↦ a * f i).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

private lemma sum_fintype_congr {α : Type*} {F₁ F₂ : Fintype α}
    (f g : α → ℂ) (h : ∀ x, f x = g x) :
    @Finset.sum α ℂ _ (@Finset.univ α F₁) f = @Finset.sum α ℂ _ (@Finset.univ α F₂) g := by
  cases Subsingleton.elim F₁ F₂; exact Finset.sum_congr rfl fun x _ ↦ h x

private lemma scalar_word_cancel (K_ram K_Z P R Q A S_down S_up : ℂ)
    (hpow : P * P⁻¹ = 1) (hmatch : K_ram * S_down = K_Z * P⁻¹ * S_up) :
    K_ram * (A * (R * (P * Q) * S_down)) = K_Z * (A * (R * Q * S_up)) := by
  calc K_ram * (A * (R * (P * Q) * S_down))
      = A * (R * (P * Q) * (K_ram * S_down)) := by ring
    _ = A * (R * (P * Q) * (K_Z * P⁻¹ * S_up)) := by rw [hmatch]
    _ = K_Z * (A * (R * Q * (P * P⁻¹) * S_up)) := by ring
    _ = K_Z * (A * (R * Q * S_up)) := by rw [hpow, mul_one]

private lemma summable_list_map_finite {α ι : Type*} (xs : List ι) (f : ι → α → ℂ)
    (hf : ∀ i ∈ xs, Set.Finite {a : α | f i a ≠ 0}) :
    Summable fun a : α ↦ (xs.map fun i ↦ f i a).sum := by
  have hfin : Set.Finite {a : α | (xs.map fun i ↦ f i a).sum ≠ 0} := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hxs := ih fun i hi ↦ hf i (List.mem_cons_of_mem x hi)
      refine ((hf x List.mem_cons_self).union hxs).subset fun a ha ↦ ?_
      simp only [List.map_cons, List.sum_cons, Set.mem_union, Set.mem_ofPred_eq] at ha ⊢
      by_contra! h
      exact ha (by rw [h.1, h.2, add_zero])
  refine summable_of_ne_finset_zero (s := hfin.toFinset) fun a ha ↦ ?_
  by_contra hne
  exact ha (hfin.mem_toFinset.mpr hne)

lemma isTwistedRegularTIE_of_ne_zero [NumberField.IsTotallyReal F]
    {d ℓ k : ℕ} (hk2 : 2 ≤ k) [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    {v₀ : New.FinPlace F} (hv₀_dvd : v₀.asIdeal ∣ 𝔫.1) (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal)
    {w₁ w₂ : New.FinPlace (quadExtField F d)}
    (hg₀ : (QBCGen.splitUMul (F := F) (d := d) (ℓ := ℓ) (𝔫 := 𝔫) v₀ hv₀ w₁ w₂).IsValid)
    (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}) {c : Quotient (quadTwistedConjSetoid F d 𝔫)}
    (hc : quadTwistedEllOrbitalTerm F d k 𝔫
      (gl2Conv (K1 (quadExtLevel F d 𝔫))
        (charProjTestFn (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ) rep₀)
        (qbcWordTestFnUp F d ℓ k 𝔫 ⟨.splitUMul v₀ hv₀ w₁ w₂, hg₀⟩ L)) c ≠ 0) :
    IsTwistedRegularTIE F d 𝔫 c := by
  have hex : ∃ (δ_F : GL (Fin 2) F) (h_conj : GL (Fin 2) (quadExtField F d)),
      Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ_F =
        h_conj * quadTwistedNormGL2 F d c.out * h_conj⁻¹ ∧ IsTotallyImaginaryElliptic δ_F := by
    by_contra hnot
    exact hc (by dsimp only [quadTwistedEllOrbitalTerm]; split_ifs with h'; exact (hnot h').elim; rfl)
  obtain ⟨h_conj, hmap, htie⟩ := hex.choose_spec
  exact ⟨hex.choose, h_conj, hmap, htie,
    tr_ne_zero_of_quadTwistedEllOrbitalTerm_ne_zero F hk2 h2 hσ 𝔫 (quadExtChar F d 𝔫 χ)
      rep₀ hv₀_dvd hv₀ hg₀ L hc hmap⟩

private lemma arch_factor_eq_twisted_rep [NumberField.IsTotallyReal F]
    {d k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) (New.𝔸f F)).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    {c : Quotient (quadTwistedConjSetoid F d 𝔫)}
    {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ)
    {γ'' : GL (Fin 2) (quadExtField F d)} (hγ''_mk : Quotient.mk (quadTwistedConjSetoid F d 𝔫) γ'' = c)
    (hγ''_norm : quadTwistedNormGL2 F d γ'' = Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ)
    {δ_F : GL (Fin 2) F} {h_conj : GL (Fin 2) (quadExtField F d)}
    (hδ_F : Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ_F =
      h_conj * quadTwistedNormGL2 F d c.out * h_conj⁻¹) :
    (∏ τ : InfinitePlace F, (ellOrbital1D k (ellAngle δ τ) + ellOrbital1D k (-ellAngle δ τ))) =
      ∏ τ : InfinitePlace F, (ellOrbital1D k (ellAngle δ_F τ) + ellOrbital1D k (-ellAngle δ_F τ)) := by
  obtain ⟨g, z₀, hgz⟩ := Quotient.exact (hγ''_mk.trans (Quotient.out_eq c).symm)
  obtain ⟨a₀, ha₀⟩ := z₀.2.1
  let z : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (Algebra.norm F) a₀)
  have hz_normSub : z ∈ quadCenterNormSub F d 𝔫 := by
    refine ⟨z₀.1, z₀.2, ?_⟩
    rw [← ha₀, quadTwistedNormGL2, quadSigmaGL2, map_scalar_gl2, map_scalar_gl2, ← map_mul]
    congr 1; exact Units.ext (algebraMap_norm_eq_mul_sigma F h2 hσ a₀.1)
  have hz_n : z ∈ gl2CenterUnitsIn 𝔫 := quadCenterNormSub_le_Z F d 𝔫 hz_normSub
  have hznorm : Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) z =
      quadTwistedNormGL2 F d z₀.1 := by
    rw [← ha₀, quadTwistedNormGL2, quadSigmaGL2, map_scalar_gl2, map_scalar_gl2, ← map_mul]
    congr 1; exact Units.ext (algebraMap_norm_eq_mul_sigma F h2 hσ a₀.1)
  have hz₀_comm (x : GL (Fin 2) (quadExtField F d)) : z₀.1 * x = x * z₀.1 :=
    gl2CenterUnitsIn_comm_gl2 z₀.2 x
  have hnorm_out : quadTwistedNormGL2 F d c.out =
      g * Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) (δ * z) * g⁻¹ := by
    have hconj := quadTwistedNormGL2_twistedConj F hσ g γ''
    have hcalc : (g * γ'' * (quadSigmaGL2 F d g)⁻¹ * z₀.1) *
          (quadSigmaGL2 F d (g * γ'' * (quadSigmaGL2 F d g)⁻¹) * quadSigmaGL2 F d z₀.1) =
        ((g * γ'' * (quadSigmaGL2 F d g)⁻¹) *
          quadSigmaGL2 F d (g * γ'' * (quadSigmaGL2 F d g)⁻¹)) * (z₀.1 * quadSigmaGL2 F d z₀.1) := by
      calc _
          = (g * γ'' * (quadSigmaGL2 F d g)⁻¹) *
              ((z₀.1 * quadSigmaGL2 F d (g * γ'' * (quadSigmaGL2 F d g)⁻¹)) * quadSigmaGL2 F d z₀.1) := by
            group
        _ = (g * γ'' * (quadSigmaGL2 F d g)⁻¹) *
              ((quadSigmaGL2 F d (g * γ'' * (quadSigmaGL2 F d g)⁻¹) * z₀.1) * quadSigmaGL2 F d z₀.1) := by
            rw [hz₀_comm]
        _ = _ := by group
    have hz_prod : z₀.1 * quadSigmaGL2 F d z₀.1 = quadTwistedNormGL2 F d z₀.1 := rfl
    rw [← hgz]
    dsimp only [quadTwistedNormGL2]
    rw [map_mul (quadSigmaGL2 F d) _ z₀.1, hcalc]
    conv_lhs at hconj => dsimp only [quadTwistedNormGL2]
    have hz_comm_F : Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) z * g⁻¹ =
        g⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) z := by
      dsimp only [z]; rw [map_scalar_gl2]
      exact Units.ext <| Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
    rw [hconj, hγ''_norm, hz_prod, ← hznorm, map_mul, mul_assoc (g * _), ← hz_comm_F]
    group
  have h1 := arch_factor_eq_of_conj_scalar F hk_odd hk3 𝔫 hZ hδ hz_n
    (by simp : 1 * δ * 1⁻¹ * z = δ * z)
  have h2 := arch_factor_eq_of_map_conj k
    (show Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ_F =
        (h_conj * g) * Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) (δ * z) *
          (h_conj * g)⁻¹ by rw [hδ_F, hnorm_out]; group)
  exact h1.trans h2

private lemma twisted_word_up_tsum_eq [NumberField.IsTotallyReal F]
    {d ℓ k : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (hk2 : 2 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    (g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid}) (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid})
    {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ)
    {γ : GL (Fin 2) (quadExtField F d)}
    (hγ_norm : quadTwistedNormGL2 F d γ = Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ) :
    let 𝔫₀ := quadExtLevel F d 𝔫
    let _ := Fintype.ofFinite (NarrowRayClassGroup 𝔫₀)
    ((Nat.card (NarrowRayClassGroup 𝔫₀) : ℂ)⁻¹) * qbcWordScalar F k 𝔫 g₀.1 L *
      ∑ c₀ : NarrowRayClassGroup 𝔫₀, ((quadExtChar F d 𝔫 χ c₀)⁻¹ : ℂ) *
        ((qbcWordUpExps F g₀.1 L).map fun n ↦
          ∑' q : Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ),
            (quadTwistedEllStabCard F d 𝔫 γ q.out : ℂ)⁻¹ *
              pureTensorGL2 (localK1 𝔫₀) (qbcUpPlaces F g₀.1 L) (qbcUpLocFactor F d 𝔫 n)
                (scalarGL (primeToIdele 𝔫₀ (rep₀ c₀))⁻¹ *
                  (q.out⁻¹ * diagEmb γ * quadSigmaGL2Adele F d q.out))).sum =
    ∑' q : Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ),
      (quadTwistedEllStabCard F d 𝔫 γ q.out : ℂ)⁻¹ *
        gl2Conv (K1 𝔫₀) (charProjTestFn 𝔫₀ (quadExtChar F d 𝔫 χ) rep₀)
          (qbcWordTestFnUp F d ℓ k 𝔫 g₀ L)
          (q.out⁻¹ * diagEmb γ * quadSigmaGL2Adele F d q.out) := by
  intro 𝔫₀ _
  have hup_c₀ (c₀ : NarrowRayClassGroup 𝔫₀) :
      ((qbcWordUpExps F g₀.1 L).map fun n ↦
          ∑' q : Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ),
            (quadTwistedEllStabCard F d 𝔫 γ q.out : ℂ)⁻¹ *
              pureTensorGL2 (localK1 𝔫₀) (qbcUpPlaces F g₀.1 L) (qbcUpLocFactor F d 𝔫 n)
                (scalarGL (primeToIdele 𝔫₀ (rep₀ c₀))⁻¹ *
                  (q.out⁻¹ * diagEmb γ * quadSigmaGL2Adele F d q.out))).sum =
        ∑' q : Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ),
          (quadTwistedEllStabCard F d 𝔫 γ q.out : ℂ)⁻¹ *
            ((qbcWordUpExps F g₀.1 L).map fun n ↦
              pureTensorGL2 (localK1 𝔫₀) (qbcUpPlaces F g₀.1 L) (qbcUpLocFactor F d 𝔫 n)
                (scalarGL (primeToIdele 𝔫₀ (rep₀ c₀))⁻¹ *
                  (q.out⁻¹ * diagEmb γ * quadSigmaGL2Adele F d q.out))).sum := by
    rw [← tsum_list_map_eq (qbcWordUpExps F g₀.1 L) _ fun n _ ↦
      summable_quadTwisted_word_term F h2 hσ 𝔫 g₀ L hδ hγ_norm (primeToIdele 𝔫₀ (rep₀ c₀)) n]
    refine tsum_congr fun q ↦ (list_map_mul_left _ _ _).symm
  have hsumm_up (c₀ : NarrowRayClassGroup 𝔫₀) :
      Summable fun q : Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ) ↦
        ((quadExtChar F d 𝔫 χ c₀)⁻¹ : ℂ) *
          ((quadTwistedEllStabCard F d 𝔫 γ q.out : ℂ)⁻¹ *
            ((qbcWordUpExps F g₀.1 L).map fun n ↦
              pureTensorGL2 (localK1 𝔫₀) (qbcUpPlaces F g₀.1 L) (qbcUpLocFactor F d 𝔫 n)
                (scalarGL (primeToIdele 𝔫₀ (rep₀ c₀))⁻¹ *
                  (q.out⁻¹ * diagEmb γ * quadSigmaGL2Adele F d q.out))).sum) := by
    have h0 : Summable fun q : Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ) ↦
        ((qbcWordUpExps F g₀.1 L).map fun n ↦
          (quadTwistedEllStabCard F d 𝔫 γ q.out : ℂ)⁻¹ *
            pureTensorGL2 (localK1 𝔫₀) (qbcUpPlaces F g₀.1 L) (qbcUpLocFactor F d 𝔫 n)
              (scalarGL (primeToIdele 𝔫₀ (rep₀ c₀))⁻¹ *
                (q.out⁻¹ * diagEmb γ * quadSigmaGL2Adele F d q.out))).sum :=
      summable_list_map_finite (qbcWordUpExps F g₀.1 L) _
        fun n _ ↦ summable_quadTwisted_word_term F h2 hσ 𝔫 g₀ L hδ hγ_norm
          (primeToIdele 𝔫₀ (rep₀ c₀)) n
    refine (h0.mul_left ((quadExtChar F d 𝔫 χ c₀)⁻¹ : ℂ)).congr fun q ↦
      congrArg (((quadExtChar F d 𝔫 χ c₀)⁻¹ : ℂ) * ·) (list_map_mul_left _ _ _).symm
  simp_rw [hup_c₀, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun c₀ _ ↦ hsumm_up c₀, ← tsum_mul_left]
  refine tsum_congr fun q ↦ ?_
  rw [charProj_conv_wordUp_eq_sum F hk2 h2 hσ 𝔫 χ rep₀ g₀ L,
    mul_left_comm ((quadTwistedEllStabCard F d 𝔫 γ q.out : ℂ)⁻¹)]
  refine congrArg (((Nat.card (NarrowRayClassGroup (quadExtLevel F d 𝔫)) : ℂ)⁻¹) *
      qbcWordScalar F k 𝔫 g₀.1 L * ·) ?_
  rw [Finset.mul_sum]
  exact sum_fintype_congr _ _ fun c₀ ↦ by
    rw [mul_left_comm ((quadTwistedEllStabCard F d 𝔫 γ q.out : ℂ)⁻¹)]

private lemma baseOrbAt_norm_eq_twisted_at [NumberField.IsTotallyReal F]
    {d ℓ k : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (hk2 : 2 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hsq : ∀ ε : (𝓞 F)ˣ, (∀ τ : InfinitePlace F, 0 < realEmb τ ((ε : 𝓞 F) : F)) →
      ∀ v : New.FinPlace F, (d : 𝓞 F) ∈ v.asIdeal → ∃ x : 𝓞 F, (ε : 𝓞 F) - x ^ 2 ∈ v.asIdeal)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    (g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid}) (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid})
    {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ)
    (htr : Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F) ≠ 0)
    {γ : GL (Fin 2) (quadExtField F d)}
    (hγ_norm : quadTwistedNormGL2 F d γ = Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ) :
    let φ_F := gl2Conv (quadRamBaseSubgroup F d 𝔫) (qbcProjTestFn F h2 hσ 𝔫 χ rep₀)
      (qbcWordTestFnDown F d ℓ k 𝔫 g₀ L)
    let φ_F₀ := gl2Conv (K1 (quadExtLevel F d 𝔫))
      (charProjTestFn (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ) rep₀)
      (qbcWordTestFnUp F d ℓ k 𝔫 g₀ L)
    ((quadRamCore F d 𝔫).relIndex (quadRamBaseSubgroup F d 𝔫) : ℂ)⁻¹ *
        baseOrbAt F k (quadRamModulus F d 𝔫) (quadRamConjAvg F d 𝔫 φ_F) δ =
      ((gl2CenterUnitsIn (quadRamModulus F d 𝔫)).relIndex (gl2CenterUnitsIn 𝔫) : ℂ)⁻¹ *
        (Nat.card (quadZ0NormOne F d 𝔫 ⧸ (quadZ0Rel F d 𝔫).subgroupOf (quadZ0NormOne F d 𝔫)) : ℂ) *
        ((∏ τ : InfinitePlace F, (ellOrbital1D k (ellAngle δ τ) + ellOrbital1D k (-ellAngle δ τ))) *
          ∑' q : Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ),
            (quadTwistedEllStabCard F d 𝔫 γ q.out : ℂ)⁻¹ *
              φ_F₀ (q.out⁻¹ * diagEmb γ * quadSigmaGL2Adele F d q.out)) := by
  intro φ_F φ_F₀
  let 𝔫₀ := quadExtLevel F d 𝔫
  let _ := Fintype.ofFinite (NarrowRayClassGroup 𝔫₀)
  have hword_down := tsum_gl2EllDoubleCoset_quadRamConjAvg_finset_sum F Finset.univ hd8 𝔫 hsq _ _
    (fun c₀ g ↦ pureTensorGL2 (localQuadRamSubgroup F d 𝔫) (qbcDownPlaces F d g₀.1 L)
      (qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L))
      (scalarGL (quadNormIdele F d hσ (primeToIdele 𝔫₀ (rep₀ c₀)))⁻¹ * g))
    (fun c₀ _ ↦ isGL2TestFn_shift_scalar (isGL2TestFn_pureTensorGL2
      (mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n) _
      fun v _ ↦ isLocalTestFn_qbcDownLocFactor F hd.pos hd8 h2 hσ 𝔫 hsplit_n _ v) _)
    (fun g ↦ qbcProj_conv_wordDown_eq_sum F (k := k) hd.pos hd8 h2 hσ 𝔫 hsplit_n χ rep₀ g₀ L g)
    hδ htr
  have hmatch_c₀ (c₀ : NarrowRayClassGroup 𝔫₀) :=
    base_orbital_word_norm_eq_twisted F hd hd8 h2 hσ 𝔫 hsplit_n g₀ L hδ htr hγ_norm
      (primeToIdele 𝔫₀ (rep₀ c₀))
  have h2ne : ((2 : ℂ) ^ qbcWordAddCount F g₀.1 L) ≠ 0 := pow_ne_zero _ two_ne_zero
  simp only [baseOrbAt, hδ, ↓reduceIte]
  rw [hword_down]
  set K_ram : ℂ := ((quadRamCore F d 𝔫).relIndex (quadRamBaseSubgroup F d 𝔫) : ℂ)⁻¹
  set K_Z : ℂ := ((gl2CenterUnitsIn (quadRamModulus F d 𝔫)).relIndex (gl2CenterUnitsIn 𝔫) : ℂ)⁻¹ *
    (Nat.card (quadZ0NormOne F d 𝔫 ⧸ (quadZ0Rel F d 𝔫).subgroupOf (quadZ0NormOne F d 𝔫)) : ℂ)
  set P : ℂ := (2 : ℂ) ^ qbcWordAddCount F g₀.1 L
  set R : ℂ := (Nat.card (NarrowRayClassGroup 𝔫₀) : ℂ)⁻¹
  set Q : ℂ := qbcWordScalar F k 𝔫 g₀.1 L
  set A : ℂ := ∏ τ : InfinitePlace F, (ellOrbital1D k (ellAngle δ τ) + ellOrbital1D k (-ellAngle δ τ))
  set S_down : ℂ := ∑ c₀ : NarrowRayClassGroup 𝔫₀, ((quadExtChar F d 𝔫 χ c₀)⁻¹ : ℂ) *
    ∑' q : Quotient (gl2EllDoubleCosetSetoid (quadRamModulus F d 𝔫) δ),
      ((gl2EllStabCard (quadRamModulus F d 𝔫) δ q.out : ℂ)⁻¹) *
        quadRamConjAvg F d 𝔫 (fun g ↦ pureTensorGL2 (localQuadRamSubgroup F d 𝔫)
          (qbcDownPlaces F d g₀.1 L) (qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L))
          (scalarGL (quadNormIdele F d hσ (primeToIdele 𝔫₀ (rep₀ c₀)))⁻¹ * g))
          (q.out⁻¹ * diagEmb δ * q.out)
  set S_up : ℂ := ∑ c₀ : NarrowRayClassGroup 𝔫₀, ((quadExtChar F d 𝔫 χ c₀)⁻¹ : ℂ) *
    ((qbcWordUpExps F g₀.1 L).map fun n ↦
      ∑' q : Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ),
        (quadTwistedEllStabCard F d 𝔫 γ q.out : ℂ)⁻¹ *
          pureTensorGL2 (localK1 𝔫₀) (qbcUpPlaces F g₀.1 L) (qbcUpLocFactor F d 𝔫 n)
            (scalarGL (primeToIdele 𝔫₀ (rep₀ c₀))⁻¹ *
              (q.out⁻¹ * diagEmb γ * quadSigmaGL2Adele F d q.out))).sum
  have hsum_match : K_ram * S_down = K_Z * P⁻¹ * S_up := by
    dsimp only [S_down, S_up]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine sum_fintype_congr _ _ fun c₀ ↦ ?_
    rw [mul_left_comm K_ram ((quadExtChar F d 𝔫 χ c₀)⁻¹ : ℂ), hmatch_c₀]
    dsimp only [K_Z, P]
    exact mul_left_comm ((quadExtChar F d 𝔫 χ c₀)⁻¹ : ℂ) _ _
  refine (scalar_word_cancel K_ram K_Z P R Q A S_down S_up (mul_inv_cancel₀ h2ne) hsum_match).trans ?_
  congr 2
  dsimp only [R, Q, S_up]
  exact twisted_word_up_tsum_eq F h2 hσ hk2 𝔫 χ rep₀ g₀ L hδ hγ_norm

lemma baseOrbAt_norm_eq_twisted [NumberField.IsTotallyReal F]
    {d ℓ k : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (hk_odd : Odd k) (hk3 : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) (New.𝔸f F)).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    (hsq : ∀ ε : (𝓞 F)ˣ, (∀ τ : InfinitePlace F, 0 < realEmb τ ((ε : 𝓞 F) : F)) →
      ∀ v : New.FinPlace F, (d : 𝓞 F) ∈ v.asIdeal → ∃ x : 𝓞 F, (ε : 𝓞 F) - x ^ 2 ∈ v.asIdeal)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    {v₀ : New.FinPlace F} (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal)
    {w₁ w₂ : New.FinPlace (quadExtField F d)}
    (hg₀ : (QBCGen.splitUMul (F := F) (d := d) (ℓ := ℓ) (𝔫 := 𝔫) v₀ hv₀ w₁ w₂).IsValid)
    (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid})
    {c : Quotient (quadTwistedConjSetoid F d 𝔫)} (hc : IsTwistedRegularTIE F d 𝔫 c)
    (c'' : ConjClasses (GL (Fin 2) F ⧸ (quadCenterNormSub F d 𝔫 ⊓ gl2CenterUnitsIn (quadRamModulus F d 𝔫))))
    (hmap : ConjClasses.map (QuotientGroup.map (quadCenterNormSub F d 𝔫 ⊓ gl2CenterUnitsIn (quadRamModulus F d 𝔫))
        (quadCenterNormSub F d 𝔫) (MonoidHom.id _) inf_le_left) c'' = quadNormClassMap F d 𝔫 ⟨c, hc⟩) :
    let g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid} := ⟨.splitUMul v₀ hv₀ w₁ w₂, hg₀⟩
    let φ_F := gl2Conv (quadRamBaseSubgroup F d 𝔫) (qbcProjTestFn F h2 hσ 𝔫 χ rep₀)
      (qbcWordTestFnDown F d ℓ k 𝔫 g₀ L)
    let φ_F₀ := gl2Conv (K1 (quadExtLevel F d 𝔫))
      (charProjTestFn (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ) rep₀)
      (qbcWordTestFnUp F d ℓ k 𝔫 g₀ L)
    ((quadRamCore F d 𝔫).relIndex (quadRamBaseSubgroup F d 𝔫) : ℂ)⁻¹ *
        baseOrbAt F k (quadRamModulus F d 𝔫) (quadRamConjAvg F d 𝔫 φ_F) c''.out.out =
      ((gl2CenterUnitsIn (quadRamModulus F d 𝔫)).relIndex (gl2CenterUnitsIn 𝔫) : ℂ)⁻¹ *
        (Nat.card (quadZ0NormOne F d 𝔫 ⧸ (quadZ0Rel F d 𝔫).subgroupOf (quadZ0NormOne F d 𝔫)) : ℂ) *
        quadTwistedEllOrbitalTerm F d k 𝔫 φ_F₀ c := by
  intro g₀ φ_F φ_F₀
  obtain ⟨γ'', hγ''_mk, hγ''_norm⟩ := exists_twisted_rep_for_cap_lift F h2 hσ 𝔫 hc c'' hmap
  let cN := quadNormClassMap F d 𝔫 ⟨c, hc⟩
  obtain ⟨hTIE_cN, htr_cN, -⟩ := (quadNormClassMap_range_iff F hd h2 hσ 𝔫 cN).mp ⟨⟨c, hc⟩, rfl⟩
  obtain ⟨h, z, hzN, hrel⟩ := conjClasses_map_rep_rel F inf_le_left (c_sub := c'') (c_sup := cN) hmap
  have hinv := isTIE_and_tr_ne_zero_of_conj_Z (quadCenterNormSub_le_gl2CenterUnits F d 𝔫 hzN) hrel
  have hδ'' : IsTotallyImaginaryElliptic c''.out.out := hinv.1.mpr hTIE_cN
  have htr'' : Matrix.trace (c''.out.out : Matrix (Fin 2) (Fin 2) F) ≠ 0 := hinv.2.mpr htr_cN
  have hLHS_eq := baseOrbAt_norm_eq_twisted_at F hd hd8 h2 hσ (by omega : 2 ≤ k) 𝔫 hsq hsplit_n
    χ rep₀ g₀ L hδ'' htr'' hγ''_norm
  have hφ_F₀ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ_F₀ :=
    isGL2TestFn_gl2Conv (isGL2TestFn_charProjTestFn (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ) rep₀)
      (isGL2TestFn_qbcWordTestFnUp F (k := k) 𝔫 g₀ L)
  have hrel_γ : (quadTwistedConjSetoid F d 𝔫).r γ'' c.out :=
    Quotient.exact (hγ''_mk.trans (Quotient.out_eq c).symm)
  have htw_tsum := quadTwisted_doubleCoset_conjSetoid_tsum F 𝔫 hφ_F₀ hrel_γ
  obtain ⟨δ_reg, h_conj_reg, hmap_reg, htie_reg, -⟩ := hc
  have hex : ∃ (δ_F : GL (Fin 2) F) (h_conj : GL (Fin 2) (quadExtField F d)),
      Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ_F =
        h_conj * quadTwistedNormGL2 F d c.out * h_conj⁻¹ ∧ IsTotallyImaginaryElliptic δ_F :=
    ⟨δ_reg, h_conj_reg, hmap_reg, htie_reg⟩
  have harch := arch_factor_eq_twisted_rep F hk_odd hk3 h2 hσ 𝔫 hZ hδ'' hγ''_mk hγ''_norm
    hex.choose_spec.choose_spec.1
  rw [hLHS_eq]
  dsimp only [quadTwistedEllOrbitalTerm]
  split_ifs with hex'
  · rw [harch, htw_tsum]
  · exact (hex' hex).elim

end OrbitalClassMatch

end Lib.HilbertGalois
