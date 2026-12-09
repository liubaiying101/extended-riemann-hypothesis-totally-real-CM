module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorClasses
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorOrbitalInv
public import Lib.HilbertGalois.Quaternion.QuadTwistedConj
public import Lib.HilbertGalois.Quaternion.SubLevelTraceBase
import Lib.HilbertGalois.Quaternion.DetTwistCharacter
import Lib.HilbertGalois.Quaternion.EllOrbitalTwist
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorLevelBase
import Lib.HilbertGalois.Quaternion.QuadTwistedEllBookSign
import Lib.HilbertGalois.Quaternion.QuadTwistedSupport
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Finite-support bridges for `quadRamConjAvg` and twisted conjugation invariance

* `finite_support_gl2EllOrbitalTerm_quadRamConjAvg`, `finite_ellDoubleCoset_support_quadRamConjAvg`:
  finite support via `exists_detTwistChar` and `sum_quadRamTestProj`.
* `quadTwisted_doubleCoset_conjSetoid_tsum`: twisted orbital sum invariance under `quadTwistedConjSetoid`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

section FiniteAndTwistedInv

lemma finite_support_gl2EllOrbitalTerm_quadRamConjAvg [NumberField.IsTotallyReal F]
    {d : ℕ} (hd8 : d % 8 = 1) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (hsq : ∀ ε : (𝓞 F)ˣ, (∀ τ : InfinitePlace F, 0 < realEmb τ ((ε : 𝓞 F) : F)) →
      ∀ v : New.FinPlace F, (d : 𝓞 F) ∈ v.asIdeal → ∃ x : 𝓞 F, (ε : 𝓞 F) - x ^ 2 ∈ v.asIdeal)
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) φ) :
    Set.Finite {c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn (quadRamModulus F d 𝔫)) |
      gl2EllOrbitalTerm k (quadRamModulus F d 𝔫) (quadRamConjAvg F d 𝔫 φ) c' ≠ 0} := by
  let 𝔪 := quadRamModulus F d 𝔫
  let _ := Fintype.ofFinite (QuadRamQuot F d 𝔫)
  let _ := Fintype.ofFinite (QuadRamChar F d 𝔫)
  have hφ'' := isGL2TestFn_quadRamCore_of_quadRamBase F hφ
  let ρ : QuadRamChar F d 𝔫 → (New.𝔸f F)ˣ →* ℂˣ := fun ψ ↦ (exists_detTwistChar F hd8 𝔫 hsq ψ).choose
  have hρ : ∀ ψ : QuadRamChar F d 𝔫,
      (∀ u : K1 𝔪, (ρ ψ u.1.det : ℂ) = evalQuadRamChar F ψ u) ∧
      (∀ γ ∈ GL2Plus F, ρ ψ (diagEmb γ).det = 1) :=
    fun ψ ↦ (exists_detTwistChar F hd8 𝔫 hsq ψ).choose_spec
  refine (Set.finite_iUnion fun ψ ↦ finite_support_gl2EllOrbitalTerm k 𝔪
    (isGL2TestFn_K1_detTwistTestFn F (hρ ψ).1 hφ'')).subset fun c' hc' ↦ ?_
  have havg : ((Nat.card (QuadRamQuot F d 𝔫) : ℂ)⁻¹) * gl2EllOrbitalTerm k 𝔪 (quadRamConjAvg F d 𝔫 φ) c' =
      ∑ ψ : QuadRamChar F d 𝔫,
        gl2EllOrbitalTerm k 𝔪 (detTwistTestFn F (ρ ψ) (quadRamTestProj F d 𝔫 ψ φ)) c' := by
    rw [← gl2EllOrbitalTerm_smul]
    have hsum_fn : ((Nat.card (QuadRamQuot F d 𝔫) : ℂ)⁻¹) • quadRamConjAvg F d 𝔫 φ =
        fun x ↦ ∑ ψ : QuadRamChar F d 𝔫, quadRamTestProj F d 𝔫 ψ φ x := by
      ext x; exact (sum_quadRamTestProj F hφ'' x).symm
    have hsum_rhs :
        (∑ ψ : QuadRamChar F d 𝔫,
          gl2EllOrbitalTerm k 𝔪 (detTwistTestFn F (ρ ψ) (quadRamTestProj F d 𝔫 ψ φ)) c') =
        ∑ ψ : QuadRamChar F d 𝔫, gl2EllOrbitalTerm k 𝔪 (quadRamTestProj F d 𝔫 ψ φ) c' :=
      Finset.sum_congr rfl fun ψ _ ↦
        gl2EllOrbitalTerm_detTwistTestFn F k 𝔪 (hρ ψ).2 (quadRamTestProj F d 𝔫 ψ φ) c'
    rw [hsum_fn, hsum_rhs]
    dsimp only [gl2EllOrbitalTerm]
    split_ifs with htie
    · have hsumm (ψ : QuadRamChar F d 𝔫) :
          Summable fun q : Quotient (gl2EllDoubleCosetSetoid 𝔪 c'.out.out) ↦
            ((gl2EllStabCard 𝔪 c'.out.out q.out : ℂ)⁻¹) *
              quadRamTestProj F d 𝔫 ψ φ (q.out⁻¹ * diagEmb c'.out.out * q.out) := by
        refine summable_of_ne_finset_zero (s := (finite_ellDoubleCoset_support F 𝔪
            (isGL2TestFn_K1_detTwistTestFn F (hρ ψ).1 hφ'') htie).toFinset) fun q hq ↦ ?_
        have h0 : detTwistTestFn F (ρ ψ) (quadRamTestProj F d 𝔫 ψ φ)
            (q.out⁻¹ * diagEmb c'.out.out * q.out) = 0 := by
          by_contra hne; exact hq ((Set.Finite.mem_toFinset _).mpr hne)
        have h0' := (mul_eq_zero.mp h0).resolve_left (Units.ne_zero _)
        simp [h0']
      rw [← Finset.mul_sum]
      congr 1
      rw [← Summable.tsum_finsetSum fun ψ _ ↦ hsumm ψ]
      refine tsum_congr fun q ↦ ?_
      rw [Finset.mul_sum]
    · simp
  have hcard : ((Nat.card (QuadRamQuot F d 𝔫) : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hne : (∑ ψ : QuadRamChar F d 𝔫,
      gl2EllOrbitalTerm k 𝔪 (detTwistTestFn F (ρ ψ) (quadRamTestProj F d 𝔫 ψ φ)) c') ≠ 0 := by
    rw [← havg]; exact mul_ne_zero hcard hc'
  obtain ⟨ψ, _, hψ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact Set.mem_iUnion.mpr ⟨ψ, hψ⟩

lemma finite_ellDoubleCoset_support_quadRamConjAvg [NumberField.IsTotallyReal F]
    {d : ℕ} (hd8 : d % 8 = 1) (𝔫 : (Ideal (𝓞 F))⁰)
    (hsq : ∀ ε : (𝓞 F)ˣ, (∀ τ : InfinitePlace F, 0 < realEmb τ ((ε : 𝓞 F) : F)) →
      ∀ v : New.FinPlace F, (d : 𝓞 F) ∈ v.asIdeal → ∃ x : 𝓞 F, (ε : 𝓞 F) - x ^ 2 ∈ v.asIdeal)
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) φ)
    {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ)
    (htr : Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F) ≠ 0) :
    Set.Finite {q : Quotient (gl2EllDoubleCosetSetoid (quadRamModulus F d 𝔫) δ) |
      quadRamConjAvg F d 𝔫 φ (q.out⁻¹ * diagEmb δ * q.out) ≠ 0} := by
  let 𝔪 := quadRamModulus F d 𝔫
  let _ := Fintype.ofFinite (QuadRamQuot F d 𝔫)
  let _ := Fintype.ofFinite (QuadRamChar F d 𝔫)
  have hφ'' := isGL2TestFn_quadRamCore_of_quadRamBase F hφ
  let ρ : QuadRamChar F d 𝔫 → (New.𝔸f F)ˣ →* ℂˣ := fun ψ ↦ (exists_detTwistChar F hd8 𝔫 hsq ψ).choose
  have hρ := fun ψ ↦ (exists_detTwistChar F hd8 𝔫 hsq ψ).choose_spec
  let c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔪) :=
    ConjClasses.mk (QuotientGroup.mk δ)
  let δ' : GL (Fin 2) F := c'.out.out
  obtain ⟨qh, hqh⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (Quotient.out_eq c').symm)
  obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective qh
  have hmk_eq : QuotientGroup.mk (s := gl2CenterUnitsIn 𝔪) (h * δ * h⁻¹) =
      QuotientGroup.mk (s := gl2CenterUnitsIn 𝔪) δ' := by
    rw [← hh, ← QuotientGroup.out_eq' c'.out, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
      ← QuotientGroup.mk_mul] at hqh
    exact hqh
  let z : GL (Fin 2) F := (h * δ * h⁻¹)⁻¹ * δ'
  have hz : z ∈ gl2CenterUnitsIn 𝔪 := QuotientGroup.eq.mp hmk_eq
  have hrel : h * δ * h⁻¹ * z = δ' := by dsimp only [z]; group
  have hinv := isTIE_and_tr_ne_zero_of_conj_Z hz.1 hrel
  have hδ' : IsTotallyImaginaryElliptic δ' := hinv.1.mp hδ
  have htr' : Matrix.trace (δ' : Matrix (Fin 2) (Fin 2) F) ≠ 0 := hinv.2.mp htr
  have hz_comm (x : GL (Fin 2) F) : x * z = z * x := by
    obtain ⟨a, ha⟩ := hz.1; rw [← ha]; exact Units.ext <| Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
  have hzA_comm (x : GL (Fin 2) (New.𝔸f F)) : diagEmb z * x = x * diagEmb z := by
    obtain ⟨a, ha⟩ := hz.1; rw [← ha]; exact Units.ext <| Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
  have hproj := gl2ProjCentralizer_eq_elemCentralizer_of_trace_ne_zero F 𝔪 htr
  have hproj' := gl2ProjCentralizer_eq_elemCentralizer_of_trace_ne_zero F 𝔪 htr'
  have hcent {x : GL (Fin 2) F} : x ∈ elemCentralizer δ ↔ h * x * h⁻¹ ∈ elemCentralizer δ' := by
    change x * δ = δ * x ↔ (h * x * h⁻¹) * δ' = δ' * (h * x * h⁻¹)
    rw [← hrel]; constructor <;> intro hc
    · calc (h * x * h⁻¹) * (h * δ * h⁻¹ * z) = h * (x * δ) * h⁻¹ * z := by group
        _ = h * (δ * x) * h⁻¹ * z := by rw [hc]
        _ = h * δ * h⁻¹ * (z * (h * x * h⁻¹)) := by rw [← hz_comm]; group
        _ = h * δ * h⁻¹ * z * (h * x * h⁻¹) := by group
    · have hc' : h * (x * δ) * h⁻¹ * z = h * (δ * x) * h⁻¹ * z := by
        calc h * (x * δ) * h⁻¹ * z = (h * x * h⁻¹) * (h * δ * h⁻¹ * z) := by group
          _ = (h * δ * h⁻¹ * z) * (h * x * h⁻¹) := hc
          _ = h * δ * h⁻¹ * (z * (h * x * h⁻¹)) := by group
          _ = h * δ * h⁻¹ * ((h * x * h⁻¹) * z) := by rw [← hz_comm]
          _ = h * (δ * x) * h⁻¹ * z := by group
      have hc'' := mul_right_cancel (b := z) hc'
      calc x * δ = h⁻¹ * (h * (x * δ) * h⁻¹) * h := by group
        _ = h⁻¹ * (h * (δ * x) * h⁻¹) * h := by rw [hc'']
        _ = δ * x := by group
  let e : Quotient (gl2EllDoubleCosetSetoid 𝔪 δ) ≃ Quotient (gl2EllDoubleCosetSetoid 𝔪 δ') :=
    { toFun := Quotient.lift (fun g ↦ Quotient.mk _ (diagEmb h * g)) fun _ _ ⟨⟨t, ht⟩, ⟨k, hk⟩, hEq⟩ ↦
        Quotient.sound ⟨⟨h * t * h⁻¹, hproj' ▸ hcent.mp (hproj ▸ ht)⟩, ⟨k, hk⟩, by
          rw [hEq, map_mul, map_mul, map_inv]; group⟩
      invFun := Quotient.lift (fun g ↦ Quotient.mk _ (diagEmb h⁻¹ * g)) fun _ _ ⟨⟨t', ht'⟩, ⟨k, hk⟩, hEq⟩ ↦
        Quotient.sound ⟨⟨h⁻¹ * t' * h, hproj ▸ hcent.mpr (by simpa [mul_assoc] using hproj' ▸ ht')⟩,
          ⟨k, hk⟩, by rw [hEq, map_mul, map_mul, map_inv]; group⟩
      left_inv := Quotient.ind fun _ ↦ by simp
      right_inv := Quotient.ind fun _ ↦ by simp }
  have hfin_c' : Set.Finite {q' : Quotient (gl2EllDoubleCosetSetoid 𝔪 δ') |
      quadRamConjAvg F d 𝔫 φ (q'.out⁻¹ * diagEmb δ' * q'.out) ≠ 0} := by
    refine (Set.finite_iUnion fun ψ ↦ finite_ellDoubleCoset_support F 𝔪
      (isGL2TestFn_K1_detTwistTestFn F (hρ ψ).1 hφ'') hδ').subset fun q' hq' ↦ ?_
    have havg : ((Nat.card (QuadRamQuot F d 𝔫) : ℂ)⁻¹) *
        quadRamConjAvg F d 𝔫 φ (q'.out⁻¹ * diagEmb δ' * q'.out) =
        ∑ ψ : QuadRamChar F d 𝔫, quadRamTestProj F d 𝔫 ψ φ (q'.out⁻¹ * diagEmb δ' * q'.out) :=
      (sum_quadRamTestProj F hφ'' _).symm
    have hne : (∑ ψ : QuadRamChar F d 𝔫,
        quadRamTestProj F d 𝔫 ψ φ (q'.out⁻¹ * diagEmb δ' * q'.out)) ≠ 0 := by
      rw [← havg]; exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) hq'
    obtain ⟨ψ, _, hψ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    refine Set.mem_iUnion.mpr ⟨ψ, ?_⟩
    change detTwistTestFn F (ρ ψ) (quadRamTestProj F d 𝔫 ψ φ) _ ≠ 0
    exact mul_ne_zero (Units.ne_zero _) hψ
  refine (hfin_c'.preimage e.injective.injOn).subset fun q hq ↦ ?_
  have heq : e q = Quotient.mk _ (diagEmb h * q.out) := by
    conv_lhs => rw [← Quotient.out_eq q]
    rfl
  obtain ⟨t, k, htk⟩ := Quotient.exact (heq.symm.trans (Quotient.out_eq (e q)).symm)
  have hteq : t.1⁻¹ * δ' * t.1 = δ' := by
    have ht_elem : t.1 ∈ elemCentralizer δ' :=
      (congrArg (fun S : Subgroup (GL (Fin 2) F) ↦ t.1 ∈ S) hproj').mp t.2
    have hcomm : δ' * t.1 = t.1 * δ' := Eq.symm ht_elem
    calc t.1⁻¹ * δ' * t.1 = t.1⁻¹ * (δ' * t.1) := mul_assoc _ _ _
      _ = t.1⁻¹ * (t.1 * δ') := by rw [hcomm]
      _ = δ' := by group
  have hconj_h : h⁻¹ * δ' * h = δ * z := by
    rw [← hrel]; calc h⁻¹ * (h * δ * h⁻¹ * z) * h = δ * (h⁻¹ * z * h) := by group
      _ = δ * (z * h⁻¹ * h) := by rw [← hz_comm h⁻¹]
      _ = δ * z := by group
  have hval : quadRamConjAvg F d 𝔫 φ ((e q).out⁻¹ * diagEmb δ' * (e q).out) =
      quadRamConjAvg F d 𝔫 φ (q.out⁻¹ * diagEmb δ * q.out) := by
    rw [htk, show (diagEmb t.1 * (diagEmb h * q.out) * k.1)⁻¹ * diagEmb δ' *
        (diagEmb t.1 * (diagEmb h * q.out) * k.1) =
        k.1⁻¹ * (q.out⁻¹ * diagEmb h⁻¹ * (diagEmb t.1⁻¹ * diagEmb δ' * diagEmb t.1) *
          diagEmb h * q.out) * k.1 by simp [mul_assoc]]
    rw [quadRamConjAvg_conj_K1 F 𝔫 hφ k.2,
      show diagEmb t.1⁻¹ * diagEmb δ' * diagEmb t.1 = diagEmb δ' by simp only [← map_mul, hteq]]
    have hzq : q.out⁻¹ * diagEmb h⁻¹ * diagEmb δ' * diagEmb h * q.out =
        diagEmb z * (q.out⁻¹ * diagEmb δ * q.out) := by
      calc q.out⁻¹ * diagEmb h⁻¹ * diagEmb δ' * diagEmb h * q.out
          = q.out⁻¹ * diagEmb (h⁻¹ * δ' * h) * q.out := by simp only [map_mul, mul_assoc]
        _ = q.out⁻¹ * (diagEmb δ * diagEmb z) * q.out := by rw [hconj_h, map_mul]
        _ = q.out⁻¹ * (diagEmb z * diagEmb δ) * q.out := by rw [← hzA_comm (diagEmb δ)]
        _ = (q.out⁻¹ * diagEmb z) * diagEmb δ * q.out := by simp only [mul_assoc]
        _ = (diagEmb z * q.out⁻¹) * diagEmb δ * q.out := by rw [← hzA_comm q.out⁻¹]
        _ = diagEmb z * (q.out⁻¹ * diagEmb δ * q.out) := by group
    rw [hzq]
    exact quadRamConjAvg_mul_diagEmb_eq F 𝔫 hφ hz _
  have hq' : quadRamConjAvg F d 𝔫 φ (q.out⁻¹ * diagEmb δ * q.out) ≠ 0 := hq
  rw [← hval] at hq'
  exact hq'

lemma quadTwisted_doubleCoset_conjSetoid_tsum {d : ℕ}
    (𝔫 : (Ideal (𝓞 F))⁰) {φ₀ : GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ}
    (hφ₀ : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) φ₀)
    {γ₁ γ₂ : GL (Fin 2) (quadExtField F d)} (hrel : (quadTwistedConjSetoid F d 𝔫).r γ₁ γ₂) :
    (∑' q : Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ₁),
        (quadTwistedEllStabCard F d 𝔫 γ₁ q.out : ℂ)⁻¹ *
          φ₀ (q.out⁻¹ * diagEmb γ₁ * quadSigmaGL2Adele F d q.out)) =
      ∑' q : Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ₂),
        (quadTwistedEllStabCard F d 𝔫 γ₂ q.out : ℂ)⁻¹ *
          φ₀ (q.out⁻¹ * diagEmb γ₂ * quadSigmaGL2Adele F d q.out) := by
  let F₀ := quadExtField F d; let 𝔫₀ := quadExtLevel F d 𝔫
  obtain ⟨h, z, hz_eq⟩ := hrel
  have hz_comm (x : GL (Fin 2) F₀) : x * z.1 = z.1 * x := by
    obtain ⟨a, ha⟩ := z.2.1; rw [← ha]; exact Units.ext <| Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
  have hzA_comm (x : GL (Fin 2) (New.𝔸f F₀)) : x * diagEmb z.1 = diagEmb z.1 * x := by
    obtain ⟨a, ha⟩ := z.2.1; rw [← ha]; exact Units.ext <| Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
  have hT_iff (t : GL (Fin 2) F₀) :
      t ∈ quadTwistedProjCentralizer F d 𝔫 γ₁ ↔ h * t * h⁻¹ ∈ quadTwistedProjCentralizer F d 𝔫 γ₂ := by
    change t * γ₁ * (quadSigmaGL2 F d t)⁻¹ * γ₁⁻¹ ∈ gl2CenterUnitsIn 𝔫₀ ↔
      (h * t * h⁻¹) * γ₂ * (quadSigmaGL2 F d (h * t * h⁻¹))⁻¹ * γ₂⁻¹ ∈ gl2CenterUnitsIn 𝔫₀
    have hconj_eq : (h * t * h⁻¹) * γ₂ * (quadSigmaGL2 F d (h * t * h⁻¹))⁻¹ * γ₂⁻¹ =
        h * (t * γ₁ * (quadSigmaGL2 F d t)⁻¹ * γ₁⁻¹) * h⁻¹ := by
      rw [← hz_eq]
      simp only [map_mul, map_inv, mul_inv_rev, inv_inv]
      calc _
          = (h * t * γ₁ * (quadSigmaGL2 F d h)⁻¹) *
              (z.1 * (quadSigmaGL2 F d h * (quadSigmaGL2 F d t)⁻¹ * (quadSigmaGL2 F d h)⁻¹) * z.1⁻¹) *
              (quadSigmaGL2 F d h * γ₁⁻¹ * h⁻¹) := by group
        _ = (h * t * γ₁ * (quadSigmaGL2 F d h)⁻¹) *
              ((quadSigmaGL2 F d h * (quadSigmaGL2 F d t)⁻¹ * (quadSigmaGL2 F d h)⁻¹) * z.1 * z.1⁻¹) *
              (quadSigmaGL2 F d h * γ₁⁻¹ * h⁻¹) := by rw [hz_comm]
        _ = h * (t * γ₁ * (quadSigmaGL2 F d t)⁻¹ * γ₁⁻¹) * h⁻¹ := by group
    rw [hconj_eq]
    exact ⟨fun ht ↦ (instNormal_gl2CenterUnitsIn 𝔫₀).conj_mem _ ht h,
      fun ht ↦ by simpa [mul_assoc] using (instNormal_gl2CenterUnitsIn 𝔫₀).conj_mem _ ht h⁻¹⟩
  let e_dc : Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ₁) ≃
      Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ₂) :=
    { toFun := Quotient.lift (fun g ↦ Quotient.mk _ (diagEmb h * g)) fun _ _ ⟨t, u, hu⟩ ↦
        Quotient.sound ⟨⟨h * t.1 * h⁻¹, (hT_iff t.1).mp t.2⟩, u, by
          rw [hu]; simp only [map_mul, map_inv]; group⟩
      invFun := Quotient.lift (fun g ↦ Quotient.mk _ ((diagEmb h)⁻¹ * g)) fun _ _ ⟨t, u, hu⟩ ↦
        Quotient.sound ⟨⟨h⁻¹ * t.1 * h, (hT_iff _).mpr (by
          rw [show h * (h⁻¹ * t.1 * h) * h⁻¹ = t.1 by group]; exact t.2)⟩, u, by
          rw [hu]; simp [mul_assoc]⟩
      left_inv := Quotient.ind fun _ ↦ by simp
      right_inv := Quotient.ind fun _ ↦ by simp }
  suffices hterm : ∀ q : Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ₁),
      (quadTwistedEllStabCard F d 𝔫 γ₂ (e_dc q).out : ℂ)⁻¹ *
        φ₀ ((e_dc q).out⁻¹ * diagEmb γ₂ * quadSigmaGL2Adele F d (e_dc q).out) =
      (quadTwistedEllStabCard F d 𝔫 γ₁ q.out : ℂ)⁻¹ *
        φ₀ (q.out⁻¹ * diagEmb γ₁ * quadSigmaGL2Adele F d q.out) from
    (tsum_congr fun q ↦ (hterm q).symm).trans
      (Equiv.tsum_eq e_dc fun q₂ ↦
        (quadTwistedEllStabCard F d 𝔫 γ₂ q₂.out : ℂ)⁻¹ *
          φ₀ (q₂.out⁻¹ * diagEmb γ₂ * quadSigmaGL2Adele F d q₂.out))
  intro q
  have heq : e_dc q = Quotient.mk _ (diagEmb h * q.out) := by
    conv_lhs => rw [← Quotient.out_eq q]
    rfl
  have hrel_q : (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ₂).r (diagEmb h * q.out) (e_dc q).out :=
    Quotient.exact (heq.symm.trans (Quotient.out_eq (e_dc q)).symm)
  obtain ⟨hφ_eq, hcard_eq⟩ := quadTwistedEllDoubleCoset_inv F 𝔫 hφ₀ hrel_q
  rw [hφ_eq, hcard_eq]
  have harg : (diagEmb h * q.out)⁻¹ * diagEmb γ₂ * quadSigmaGL2Adele F d (diagEmb h * q.out) =
      (q.out⁻¹ * diagEmb γ₁ * quadSigmaGL2Adele F d q.out) * diagEmb z.1 := by
    rw [← hz_eq]
    simp only [map_mul, map_inv, quadSigmaGL2Adele_diagEmb, mul_inv_rev]
    calc _
        = (q.out⁻¹ * diagEmb γ₁ * (diagEmb (quadSigmaGL2 F d h))⁻¹) *
            (diagEmb z.1 * (diagEmb (quadSigmaGL2 F d h) * quadSigmaGL2Adele F d q.out)) := by group
      _ = (q.out⁻¹ * diagEmb γ₁ * (diagEmb (quadSigmaGL2 F d h))⁻¹) *
            ((diagEmb (quadSigmaGL2 F d h) * quadSigmaGL2Adele F d q.out) * diagEmb z.1) := by
          rw [← hzA_comm]
      _ = (q.out⁻¹ * diagEmb γ₁ * quadSigmaGL2Adele F d q.out) * diagEmb z.1 := by group
  rw [harg, hφ₀.2.1 _ z.2.2]
  let S₁ := quadTwistedProjCentralizer F d 𝔫 γ₁ ⊓ ((K1 𝔫₀).map (MulAut.conj q.out).toMonoidHom).comap diagEmb
  let S₂ := quadTwistedProjCentralizer F d 𝔫 γ₂ ⊓
    ((K1 𝔫₀).map (MulAut.conj (diagEmb h * q.out)).toMonoidHom).comap diagEmb
  let eS : S₁ ≃* S₂ :=
    { toFun := fun t ↦ ⟨h * t.1 * h⁻¹, (hT_iff t.1).mp t.2.1, by
        obtain ⟨u, hu, hu_eq⟩ := t.2.2
        refine ⟨u, hu, ?_⟩
        change (diagEmb h * q.out) * u * (diagEmb h * q.out)⁻¹ = diagEmb (h * t.1 * h⁻¹)
        have hq_eq : q.out * u * q.out⁻¹ = diagEmb t.1 := hu_eq
        rw [show (diagEmb h * q.out) * u * (diagEmb h * q.out)⁻¹ =
            diagEmb h * (q.out * u * q.out⁻¹) * (diagEmb h)⁻¹ by group, hq_eq]
        simp only [← map_inv, ← map_mul]⟩
      invFun := fun t ↦ ⟨h⁻¹ * t.1 * h, (hT_iff _).mpr (by simpa [mul_assoc] using t.2.1), by
        obtain ⟨u, hu, hu_eq⟩ := t.2.2
        refine ⟨u, hu, ?_⟩
        change q.out * u * q.out⁻¹ = diagEmb (h⁻¹ * t.1 * h)
        have : (diagEmb h * q.out) * u * (diagEmb h * q.out)⁻¹ = diagEmb t.1 := hu_eq
        rw [show q.out * u * q.out⁻¹ = (diagEmb h)⁻¹ * ((diagEmb h * q.out) * u * (diagEmb h * q.out)⁻¹) *
            diagEmb h by group, this]
        simp only [← map_inv, ← map_mul]⟩
      left_inv := fun ⟨t, _⟩ ↦ Subtype.ext (by group)
      right_inv := fun ⟨t, _⟩ ↦ Subtype.ext (by group)
      map_mul' := fun ⟨a, _⟩ ⟨b, _⟩ ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  have hQ : (S₂ ⧸ (gl2CenterUnitsIn 𝔫₀).subgroupOf S₂) ≃ (S₁ ⧸ (gl2CenterUnitsIn 𝔫₀).subgroupOf S₁) :=
    QuotientGroup.congr ((gl2CenterUnitsIn 𝔫₀).subgroupOf S₁) ((gl2CenterUnitsIn 𝔫₀).subgroupOf S₂) eS
      (Subgroup.ext fun t ↦ by
        simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
        constructor
        · rintro ⟨s, hs, rfl⟩; exact (instNormal_gl2CenterUnitsIn 𝔫₀).conj_mem _ hs h
        · intro ht
          refine ⟨eS.symm t, ?_, eS.apply_symm_apply t⟩
          change h⁻¹ * t.1 * h ∈ gl2CenterUnitsIn 𝔫₀
          simpa only [inv_inv] using (instNormal_gl2CenterUnitsIn 𝔫₀).conj_mem _ ht h⁻¹) |>.symm
  change (Nat.card (S₂ ⧸ (gl2CenterUnitsIn 𝔫₀).subgroupOf S₂) : ℂ)⁻¹ * _ =
    (Nat.card (S₁ ⧸ (gl2CenterUnitsIn 𝔫₀).subgroupOf S₁) : ℂ)⁻¹ * _
  rw [Nat.card_congr hQ]

lemma quadRamConjAvg_const_mul_finset_sum {ι : Type*} (s : Finset ι)
    {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰) (c : ℂ) (a : ι → ℂ) (f : ι → GL (Fin 2) (New.𝔸f F) → ℂ)
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : ∀ g, φ g = c * ∑ i ∈ s, a i * f i g)
    (x : GL (Fin 2) (New.𝔸f F)) :
    quadRamConjAvg F d 𝔫 φ x = c * ∑ i ∈ s, a i * quadRamConjAvg F d 𝔫 (f i) x := by
  let _ := Fintype.ofFinite (QuadRamQuot F d 𝔫)
  simp only [quadRamConjAvg_eq_sum]
  calc ∑ u : QuadRamQuot F d 𝔫, φ (u.out.1 * x * u.out.1⁻¹)
      = ∑ u : QuadRamQuot F d 𝔫, c * ∑ i ∈ s, a i * f i (u.out.1 * x * u.out.1⁻¹) :=
        Finset.sum_congr rfl fun u _ ↦ hφ _
    _ = c * ∑ u : QuadRamQuot F d 𝔫, ∑ i ∈ s, a i * f i (u.out.1 * x * u.out.1⁻¹) := by
        rw [← Finset.mul_sum]
    _ = c * ∑ i ∈ s, ∑ u : QuadRamQuot F d 𝔫, a i * f i (u.out.1 * x * u.out.1⁻¹) := by
        rw [Finset.sum_comm]
    _ = c * ∑ i ∈ s, a i * ∑ u : QuadRamQuot F d 𝔫, f i (u.out.1 * x * u.out.1⁻¹) := by
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

lemma tsum_gl2EllDoubleCoset_quadRamConjAvg_finset_sum [NumberField.IsTotallyReal F]
    {ι : Type*} (s : Finset ι) {d : ℕ} (hd8 : d % 8 = 1) (𝔫 : (Ideal (𝓞 F))⁰)
    (hsq : ∀ ε : (𝓞 F)ˣ, (∀ τ : InfinitePlace F, 0 < realEmb τ ((ε : 𝓞 F) : F)) →
      ∀ v : New.FinPlace F, (d : 𝓞 F) ∈ v.asIdeal → ∃ x : 𝓞 F, (ε : 𝓞 F) - x ^ 2 ∈ v.asIdeal)
    (c : ℂ) (a : ι → ℂ) (f : ι → GL (Fin 2) (New.𝔸f F) → ℂ)
    (hf : ∀ i ∈ s, IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) (f i))
    {φ : GL (Fin 2) (New.𝔸f F) → ℂ} (hφ : ∀ g, φ g = c * ∑ i ∈ s, a i * f i g)
    {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ)
    (htr : Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F) ≠ 0) :
    (∑' q : Quotient (gl2EllDoubleCosetSetoid (quadRamModulus F d 𝔫) δ),
        ((gl2EllStabCard (quadRamModulus F d 𝔫) δ q.out : ℂ)⁻¹) *
          quadRamConjAvg F d 𝔫 φ (q.out⁻¹ * diagEmb δ * q.out)) =
      c * ∑ i ∈ s, a i * ∑' q : Quotient (gl2EllDoubleCosetSetoid (quadRamModulus F d 𝔫) δ),
        ((gl2EllStabCard (quadRamModulus F d 𝔫) δ q.out : ℂ)⁻¹) *
          quadRamConjAvg F d 𝔫 (f i) (q.out⁻¹ * diagEmb δ * q.out) := by
  have hsumm : ∀ i ∈ s, Summable fun q : Quotient (gl2EllDoubleCosetSetoid (quadRamModulus F d 𝔫) δ) ↦
      a i * (((gl2EllStabCard (quadRamModulus F d 𝔫) δ q.out : ℂ)⁻¹) *
        quadRamConjAvg F d 𝔫 (f i) (q.out⁻¹ * diagEmb δ * q.out)) := fun i hi ↦ by
    refine summable_of_ne_finset_zero (s := (finite_ellDoubleCoset_support_quadRamConjAvg F hd8 𝔫
      hsq (hf i hi) hδ htr).toFinset) fun q hq ↦ ?_
    have h0 : quadRamConjAvg F d 𝔫 (f i) (q.out⁻¹ * diagEmb δ * q.out) = 0 := by
      by_contra hne; exact hq ((Set.Finite.mem_toFinset _).mpr hne)
    simp [h0]
  calc (∑' q : Quotient (gl2EllDoubleCosetSetoid (quadRamModulus F d 𝔫) δ),
        ((gl2EllStabCard (quadRamModulus F d 𝔫) δ q.out : ℂ)⁻¹) *
          quadRamConjAvg F d 𝔫 φ (q.out⁻¹ * diagEmb δ * q.out))
      = ∑' q : Quotient (gl2EllDoubleCosetSetoid (quadRamModulus F d 𝔫) δ),
          c * ∑ i ∈ s, a i * (((gl2EllStabCard (quadRamModulus F d 𝔫) δ q.out : ℂ)⁻¹) *
            quadRamConjAvg F d 𝔫 (f i) (q.out⁻¹ * diagEmb δ * q.out)) := by
        refine tsum_congr fun q ↦ ?_
        rw [quadRamConjAvg_const_mul_finset_sum F s 𝔫 c a f hφ,
          mul_left_comm _ c, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_left_comm _ (a i)]
    _ = c * ∑' q : Quotient (gl2EllDoubleCosetSetoid (quadRamModulus F d 𝔫) δ), ∑ i ∈ s,
          a i * (((gl2EllStabCard (quadRamModulus F d 𝔫) δ q.out : ℂ)⁻¹) *
            quadRamConjAvg F d 𝔫 (f i) (q.out⁻¹ * diagEmb δ * q.out)) := tsum_mul_left
    _ = c * ∑ i ∈ s, ∑' q : Quotient (gl2EllDoubleCosetSetoid (quadRamModulus F d 𝔫) δ),
          a i * (((gl2EllStabCard (quadRamModulus F d 𝔫) δ q.out : ℂ)⁻¹) *
            quadRamConjAvg F d 𝔫 (f i) (q.out⁻¹ * diagEmb δ * q.out)) := by
        rw [Summable.tsum_finsetSum hsumm]
    _ = _ := congrArg (c * ·) (Finset.sum_congr rfl fun i _ ↦ tsum_mul_left)

end FiniteAndTwistedInv

end Lib.HilbertGalois
