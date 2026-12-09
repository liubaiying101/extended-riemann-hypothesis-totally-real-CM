module

public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
import Lib.BrumerStark.Core.SmoothedLValues
import Lib.BrumerStark.Core.TrivialZeroFree
import Lib.HilbertModularForms.Hecke.CuspConstantTerms
import Lib.LFunctions.Factorization
import Lib.TateThesis.EulerFactorsInverse
import Lib.TateThesis.HeckeTheoremConj
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Nonvanishing

/-!
# Cusp, Ideal-Exponent, Parity, and Odd `L`-Value Nonvanishing Helpers

Shared arithmetic and cusp helpers for integral constant-term congruences:
1. `nonempty_of_noRootsOfUnityCongOne`: `NoRootsOfUnityCongOne F H T → T.Nonempty`.
2. Exponent calculus for `narrowRayModulus`, yielding `pPartIdeal_wkLevel_eq` and `Squarefree (prodIdeal S).1`.
3. `normConstTerm_eq_of_dvd`: level-independence of `normConstTerm` via `tendsto_rawConstTerm`.
4. `exists_pUnram_not_CInfty_cusp`: explicit matrix in `CuspPUnram p 𝔫 \ CInftySet 𝔫 𝔫`.
5. `evalSignedChar_stdInftyCuspRep`, `isTotallyOddChar_of_artin`, and
   `heckeLContinued_one_sub_ne_zero_of_odd` (nonvanishing of `L(χ, 1 - k)` for odd `k ≥ 1`).
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
  Lib.BrumerStark
open scoped Matrix nonZeroDivisors NumberField

/-! ### 1. `T.Nonempty` from `NoRootsOfUnityCongOne` -/

theorem nonempty_of_noRootsOfUnityCongOne {F H : Type} [Field F] [Field H] [NumberField H]
    [Algebra F H] {T : Finset (HeightOneSpectrum (𝓞 F))} (hT : NoRootsOfUnityCongOne F H T) :
    T.Nonempty := by
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hval : (-1 : 𝓞 H) = 1 := congrArg Units.val <|
    hT (-1) (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, by simp⟩) (by simp [hemp])
  exact (by norm_num : (2 : 𝓞 H) ≠ 0) (by linear_combination -hval)
/-! ### 2. Ideal exponent calculus for `narrowRayModulus` and `pPartIdeal` -/
section IdealExponents
variable {F : Type} [Field F] [NumberField F]
theorem narrowRayModulus_dvd_of_exponent_le {I J : (Ideal (𝓞 F))⁰}
    (h : ∀ v : HeightOneSpectrum (𝓞 F),
      (narrowRayModulus I).exponent v ≤ (narrowRayModulus J).exponent v) : I.1 ∣ J.1 := by
  rw [Ideal.dvd_iff_le]; intro y hy
  exact (narrowRayModulus I).mem_finitePart_of_forall_mem_pow_exponent fun v _ ↦
    Ideal.le_of_dvd ((pow_dvd_pow v.asIdeal (h v)).trans
      ((narrowRayModulus J).pow_exponent_dvd_finitePart v)) hy
theorem ideal0_eq_of_forall_exponent_eq {I J : (Ideal (𝓞 F))⁰}
    (h : ∀ v : HeightOneSpectrum (𝓞 F),
      (narrowRayModulus I).exponent v = (narrowRayModulus J).exponent v) : I = J :=
  Subtype.ext (le_antisymm
    (Ideal.le_of_dvd (narrowRayModulus_dvd_of_exponent_le fun v ↦ (h v).ge))
    (Ideal.le_of_dvd (narrowRayModulus_dvd_of_exponent_le fun v ↦ (h v).le)))
theorem narrowRayModulus_exponent_one (v : HeightOneSpectrum (𝓞 F)) :
    (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)).exponent v = 0 := by
  by_contra hne
  have hv : v.asIdeal ∣ (1 : Ideal (𝓞 F)) := (Modulus.mem_support_iff (narrowRayModulus 1) v).mp
    ((Modulus.mem_support_iff_exponent_ne_zero _ v).mpr hne)
  exact v.isPrime.ne_top (top_unique (Ideal.le_of_dvd (by simpa [Ideal.one_eq_top] using hv)))

theorem narrowRayModulus_exponent_mul (I J : (Ideal (𝓞 F))⁰) (v : HeightOneSpectrum (𝓞 F)) :
    (narrowRayModulus (I * J)).exponent v =
      (narrowRayModulus I).exponent v + (narrowRayModulus J).exponent v := by
  rw [Modulus.exponent_def, Modulus.exponent_def, Modulus.exponent_def]
  change (Associates.mk v.asIdeal).count (Associates.mk (I.1 * J.1)).factors =
    (Associates.mk v.asIdeal).count (Associates.mk I.1).factors +
      (Associates.mk v.asIdeal).count (Associates.mk J.1).factors
  rw [← Associates.mk_mul_mk]
  exact Associates.count_mul (Associates.mk_ne_zero.mpr (nonZeroDivisors.ne_zero I.2))
    (Associates.mk_ne_zero.mpr (nonZeroDivisors.ne_zero J.2)) v.associates_irreducible

theorem narrowRayModulus_exponent_pow (I : (Ideal (𝓞 F))⁰) (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    (narrowRayModulus (I ^ n)).exponent v = n * (narrowRayModulus I).exponent v := by
  induction n with
  | zero => simp [narrowRayModulus_exponent_one]
  | succ n ih => rw [pow_succ, narrowRayModulus_exponent_mul, ih]; ring

theorem narrowRayModulus_exponent_primeIdeal0 (w v : HeightOneSpectrum (𝓞 F)) :
    (narrowRayModulus (primeIdeal0 w)).exponent v = open Classical in if v = w then 1 else 0 := by
  classical
  rw [Modulus.exponent_def]
  change (Associates.mk v.asIdeal).count (Associates.mk w.asIdeal).factors = _
  by_cases hvw : v = w
  · subst hvw; simp [Associates.count_self v.associates_irreducible]
  · have hne : Associates.mk v.asIdeal ≠ Associates.mk w.asIdeal := fun h ↦ hvw <|
      HeightOneSpectrum.ext (associated_iff_eq.mp (Associates.mk_eq_mk_iff_associated.mp h))
    simp [hvw, Associates.count_eq_zero_of_ne v.associates_irreducible w.associates_irreducible hne]

theorem narrowRayModulus_exponent_prod_pow (S : Finset (HeightOneSpectrum (𝓞 F)))
    (e : HeightOneSpectrum (𝓞 F) → ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    (narrowRayModulus (∏ w ∈ S, primeIdeal0 w ^ e w)).exponent v =
      open Classical in if v ∈ S then e v else 0 := by
  classical
  induction S using Finset.induction with
  | empty => simp [narrowRayModulus_exponent_one]
  | @insert w S hw ih =>
    rw [Finset.prod_insert hw, narrowRayModulus_exponent_mul, narrowRayModulus_exponent_pow,
      narrowRayModulus_exponent_primeIdeal0, ih]
    by_cases hvw : v = w
    · subst hvw; simp [hw]
    · simp [hvw]

theorem narrowRayModulus_exponent_prodIdeal (S : Finset (HeightOneSpectrum (𝓞 F)))
    (v : HeightOneSpectrum (𝓞 F)) :
    (narrowRayModulus (prodIdeal S)).exponent v = open Classical in if v ∈ S then 1 else 0 := by
  simpa [prodIdeal] using narrowRayModulus_exponent_prod_pow S (fun _ ↦ 1) v

theorem squarefree_prodIdeal (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Squarefree (prodIdeal S).1 := by
  intro I hI
  rw [isUnit_iff_dvd_one]
  have hI0 : I ∈ (Ideal (𝓞 F))⁰ := mem_nonZeroDivisors_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hI
    exact nonZeroDivisors.ne_zero (prodIdeal S).2 (zero_dvd_iff.mp hI)
  let I0 : (Ideal (𝓞 F))⁰ := ⟨I, hI0⟩
  have hexp (v : HeightOneSpectrum (𝓞 F)) : (narrowRayModulus I0).exponent v = 0 := by
    have hle := Modulus.exponent_mono (𝔪 := narrowRayModulus (I0 * I0))
      (𝔫 := narrowRayModulus (prodIdeal S))
      (Modulus.dvd_iff.mpr ⟨show (I0 * I0).1 ∣ (prodIdeal S).1 from hI, Finset.Subset.refl _⟩) v
    rw [narrowRayModulus_exponent_mul, narrowRayModulus_exponent_prodIdeal] at hle
    split_ifs at hle <;> omega
  have hI1 : I0 = 1 := ideal0_eq_of_forall_exponent_eq fun v ↦ by
    rw [hexp v, narrowRayModulus_exponent_one]
  exact dvd_of_eq (congrArg Subtype.val hI1)

theorem isCoprime_of_disjoint_support {I J : (Ideal (𝓞 F))⁰}
    (h : Disjoint (narrowRayModulus I).support (narrowRayModulus J).support) :
    IsCoprime I.1 J.1 := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hne
  obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal (I.1 ⊔ J.1) hne
  have hMbot : M ≠ ⊥ := fun hbot ↦ nonZeroDivisors.ne_zero I.2 (by
    rw [Ideal.zero_eq_bot]; exact le_bot_iff.mp (le_sup_left.trans (hle.trans hbot.le)))
  let v : HeightOneSpectrum (𝓞 F) := ⟨M, hMmax.isPrime, hMbot⟩
  exact Finset.disjoint_left.mp h
    ((Modulus.mem_support_iff (narrowRayModulus I) v).mpr (Ideal.dvd_iff_le.mpr (le_sup_left.trans hle)))
    ((Modulus.mem_support_iff (narrowRayModulus J) v).mpr (Ideal.dvd_iff_le.mpr (le_sup_right.trans hle)))

theorem pPartIdeal_wkLevel_eq (p : ℕ) {𝔠 : (Ideal (𝓞 F))⁰}
    {T : Finset (HeightOneSpectrum (𝓞 F))}
    (h𝔠_p : ∀ v ∈ (narrowRayModulus 𝔠).support, (p : 𝓞 F) ∈ v.asIdeal)
    (hT_p : ∀ v ∈ T, (p : 𝓞 F) ∉ v.asIdeal) :
    (∀ v ∈ T, ¬ v.asIdeal ∣ 𝔠.1) ∧ pPartIdeal p (wkLevel 𝔠 T ∅ .one) = 𝔠 := by
  have hT_ndvd : ∀ v ∈ T, ¬ v.asIdeal ∣ 𝔠.1 := fun v hv hd ↦
    hT_p v hv (h𝔠_p v ((Modulus.mem_support_iff _ v).mpr hd))
  refine ⟨hT_ndvd, ideal0_eq_of_forall_exponent_eq fun v ↦ ?_⟩
  classical
  rw [pPartIdeal, narrowRayModulus_exponent_prod_pow]
  have hwk : wkLevel 𝔠 T ∅ .one = 𝔠 * prodIdeal T := by simp [wkLevel]
  rw [hwk, narrowRayModulus_exponent_mul, narrowRayModulus_exponent_prodIdeal]
  by_cases hv : v ∈ (narrowRayModulus 𝔠).support
  · have hvp : (p : 𝓞 F) ∈ v.asIdeal := h𝔠_p v hv
    have hvT : v ∉ T := fun h ↦ hT_p v h hvp
    have hv_wk : v ∈ (narrowRayModulus (𝔠 * prodIdeal T)).support :=
      (Modulus.mem_support_iff _ v).mpr (dvd_mul_of_dvd_left ((Modulus.mem_support_iff _ v).mp hv) _)
    simp [hv_wk, hvp, hvT]
  · have hexp0 : (narrowRayModulus 𝔠).exponent v = 0 :=
      not_ne_iff.mp ((Modulus.mem_support_iff_exponent_ne_zero _ v).not.mp hv)
    by_cases hvp : (p : 𝓞 F) ∈ v.asIdeal
    · have hvT : v ∉ T := fun h ↦ hT_p v h hvp
      simp [hexp0, hvT]
    · simp [hvp, hexp0]

end IdealExponents

/-! ### 3. Level-independence of `normConstTerm` and explicit non-`∞` `p`-unramified cusp -/

section Cusps

variable {F : Type} [Field F] [NumberField F]

theorem normConstTerm_eq_of_dvd [NumberField.IsTotallyReal F] (P : PolarizationData F) {k : ℤ}
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (hdvd : 𝔫₁.1 ∣ 𝔫₂.1) {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫₁)) (𝒜 : CuspRep F) :
    normConstTerm P k 𝔫₂ f 𝒜 = normConstTerm P k 𝔫₁ f 𝒜 := by
  have hraw : rawConstTerm 𝔫₂ f (cuspRepToGL P 𝒜) = rawConstTerm 𝔫₁ f (cuspRepToGL P 𝒜) :=
    rawConstTerm_eq_of_tendsto (ModularForms_antitone k (K1_antitone_of_dvd hdvd) hf)
      (tendsto_rawConstTerm hf (cuspRepToGL P 𝒜))
  dsimp only [normConstTerm]
  change rawConstTerm 𝔫₂ f (cuspRepToGL P 𝒜) * _ * _ * _ =
    rawConstTerm 𝔫₁ f (cuspRepToGL P 𝒜) * _ * _ * _
  rw [hraw]

/-- Explicit matrix `g ∈ GL₂(𝔸ᶠ)` (`[[0, 1], [1, 0]]` at `t₀`, `I₂` elsewhere) lying in
`CuspPUnram p 𝔫 \ CInftySet 𝔫 𝔫` whenever `t₀ ∣ 𝔫` and `t₀ ∤ pPartIdeal p 𝔫`. -/
theorem exists_pUnram_not_CInfty_cusp (p : ℕ) {𝔫 : (Ideal (𝓞 F))⁰}
    {t₀ : HeightOneSpectrum (𝓞 F)} (ht₀_dvd : t₀.asIdeal ∣ 𝔫.1)
    (ht₀_ndvd : ¬ t₀.asIdeal ∣ (pPartIdeal p 𝔫).1) :
    ∃ g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F],
      mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 ∧ mkAdelicCusp 𝔫 g ∉ CInftySet 𝔫 𝔫 := by
  let e : 𝔸ᶠ[𝓞 F, F] := FiniteAdeleRing.single F t₀ (1 : t₀.adicCompletion F)
  have he_sq : e * e = e := by
    ext v; rw [FiniteAdeleRing.mul_apply]
    by_cases hv : v = t₀
    · subst hv; simp [e]
    · simp [e, hv]
  let M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] := !![1 - e, e; e, 1 - e]
  have hMM : M * M = 1 := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, Fin.isValue, ↓reduceIte,
        Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
    · rw [show (1 - e) * (1 - e) + e * e = 1 + 2 * (e * e - e) by ring, he_sq]; ring
    · rw [show (1 - e) * e + e * (1 - e) = 2 * (e - e * e) by ring, he_sq]; ring
    · rw [show e * (1 - e) + (1 - e) * e = 2 * (e - e * e) by ring, he_sq]; ring
    · rw [show e * e + (1 - e) * (1 - e) = 1 + 2 * (e * e - e) by ring, he_sq]; ring
  let g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := Units.mk M M hMM hMM
  have hinv0 (v : HeightOneSpectrum (𝓞 F)) : invCol g 0 v = (1 - e) v := rfl
  have hinv1 (v : HeightOneSpectrum (𝓞 F)) : invCol g 1 v = e v := rfl
  refine ⟨g, ?_, ?_⟩
  · change cuspInftyPred (pPartIdeal p 𝔫) 𝔫 g
    intro v; rw [hinv0, hinv1]
    by_cases hv : v = t₀
    · subst hv
      have hexp0 : (narrowRayModulus (pPartIdeal p 𝔫)).exponent v = 0 :=
        not_ne_iff.mp ((Modulus.mem_support_iff_exponent_ne_zero _ v).not.mp
          ((Modulus.mem_support_iff _ v).not.mpr ht₀_ndvd))
      simp [hexp0, e]
    · simp [e, hv]
  · change ¬ cuspInftyPred 𝔫 𝔫 g
    intro h
    have ht := h t₀
    rw [hinv0, hinv1] at ht
    have hpos : 0 < (narrowRayModulus 𝔫).exponent t₀ :=
      Modulus.exponent_pos_of_mem_support ((Modulus.mem_support_iff _ t₀).mpr ht₀_dvd)
    have hsub : (1 - e) t₀ = 0 := by simp [e]
    have he1 : e t₀ = 1 := by simp [e]
    rw [hsub, he1, map_zero, map_one, max_eq_right zero_le, mul_one, min_self] at ht
    have hlt : WithZero.exp (-((narrowRayModulus 𝔫).exponent t₀ : ℤ)) < 1 :=
      WithZero.exp_lt_one_iff.mpr (by omega)
    exact not_lt.mpr ht hlt

theorem evalSignedChar_stdInftyCuspRep [NumberField.IsTotallyReal F] (P : PolarizationData F)
    {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) (cl : NarrowClassGroup F) :
    evalSignedChar χ (stdInftyCuspRep cl).a (cuspB P (stdInftyCuspRep cl))⁻¹ = 1 := by
  classical
  have ha : (stdInftyCuspRep cl).a = 1 := by simp [stdInftyCuspRep, CuspRep.a]
  have hc : (stdInftyCuspRep cl).c = 0 := by simp [stdInftyCuspRep, CuspRep.c]
  have hb : cuspB P (stdInftyCuspRep cl) = 1 := Units.ext <| by simp [cuspB, ha, hc]
  rw [ha, hb, inv_one, evalSignedChar, dite_eq_right one_ne_zero]
  have hsgn : (∏ w : {w : InfinitePlace F // w.IsReal},
      if 0 < realEmb w.1 (1 : F) then (1 : ℂ) else (-1 : ℂ) ^ (charSign χ w).val) = 1 :=
    Finset.prod_eq_one fun w _ ↦ by simp
  have hu1 : Units.mk0 (1 : F) one_ne_zero = 1 := Units.ext rfl
  have hI : toPrincipalIdeal (𝓞 F) F (Units.mk0 (1 : F) one_ne_zero) * (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) = 1 := by
    rw [hu1, map_one, mul_one]
  rw [hsgn, one_mul, hI, charOnFracIdeal, dite_eq_left (one_mem _)]
  have h1 : rayClassMk (narrowRayModulus 𝔫) ⟨1, one_mem _⟩ = 1 := map_one _
  rw [h1, map_one, Units.val_one]

end Cusps

/-! ### 4. Parity of odd Galois characters and nonvanishing of `L(χ, 1 - k)` for odd `k ≥ 1` -/

section ParityAndLValues

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

theorem isTotallyOddChar_of_artin {𝔠 : (Ideal (𝓞 F))⁰}
    (hadm : IsAdmissibleModulus F H (narrowRayModulus 𝔠))
    {χ : (H ≃ₐ[F] H) →* ℂˣ} (hχ_odd : χ (cmConjAut F H) = -1) :
    IsTotallyOddChar (χ.comp (rayClassArtinMap (narrowRayModulus 𝔠) hadm)) := by
  intro w
  let ψ := χ.comp (rayClassArtinMap (narrowRayModulus 𝔠) hadm)
  let hψ := HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔠) ψ
  have hneg : InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2
      ((-1 : (w.1.Completion)ˣ) : w.1.Completion) < 0 := by simp
  have hval : hψ.infiniteComponent w.1 (-1) = -1 := by
    rw [HeckeCharacter.infiniteComponent_apply]
    change HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔠) ψ
      (IdeleClassGroup.ofCompletion (𝓞 F) F w.1 (-1)) = -1
    rw [HeckeCharacter.ofRayClassCharacter_apply, MonoidHom.comp_apply,
      rayClassArtinMap_rayClassQuotient, ideleClassArtinMap_ofCompletion_of_neg w.1 hneg, hχ_odd]
  have hne0 : hψ.infinityType.realParity w ≠ 0 := fun h0 ↦ by
    have hone := (HeckeCharacter.infiniteComponent_neg_one_eq_one_iff hψ w).mpr h0
    rw [hval] at hone
    exact (by norm_num : (-1 : ℂ) ≠ 1) (congrArg Units.val hone)
  change hψ.infinityType.realParity w = 1
  generalize hψ.infinityType.realParity w = ε at hne0 ⊢
  revert ε hne0; decide

omit [NumberField.IsTotallyReal F] [NumberField.IsCMField H] in
/-- Nonvanishing of `L(χ, s)` for `1 ≤ Re(s)` and `s ≠ 1`. -/
theorem heckeLContinued_ne_zero_of_one_le_re {χ : (H ≃ₐ[F] H) →* ℂˣ}
    {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) :
    New.Tower.heckeLContinued (galCharToHecke F H χ) (galCharToHecke_isFiniteOrder F H χ) s ≠ 0 := by
  classical
  intro h0
  let f : ((H ≃ₐ[F] H) →* ℂˣ) → ℂ → ℂ := fun ρ ↦
    New.Tower.heckeLContinued (galCharToHecke F H ρ) (galCharToHecke_isFiniteOrder F H ρ)
  have hord := New.Tower.order_dedekindZetaC_eq_sum F H s
  have hH_an := TauCeti.LFunctions.analyticAt_dedekindZetaC H hs1
  have hH_ord : meromorphicOrderAt (TauCeti.LFunctions.dedekindZetaC H) s = 0 := by
    rw [hH_an.meromorphicOrderAt_eq,
      hH_an.analyticOrderAt_eq_zero.mpr (TauCeti.LFunctions.dedekindZetaC_ne_zero_of_one_le_re H hs hs1)]; rfl
  rw [hH_ord, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ χ)] at hord
  have han (ρ : (H ≃ₐ[F] H) →* ℂˣ) : AnalyticAt ℂ (f ρ) s :=
    (New.Tower.heckeLContinued_differentiableOn _ _).analyticAt (isOpen_compl_singleton.mem_nhds hs1)
  have hnonneg : (0 : WithTop ℤ) ≤ ∑ ρ ∈ Finset.univ.erase χ, meromorphicOrderAt (f ρ) s :=
    Finset.sum_nonneg fun ρ _ ↦ (han ρ).meromorphicOrderAt_nonneg
  have hχ_pos : (0 : WithTop ℤ) < meromorphicOrderAt (f χ) s := by
    rw [(han χ).meromorphicOrderAt_eq]
    cases h : analyticOrderAt (f χ) s with
    | top => simp
    | coe n =>
      have hn0 : n ≠ 0 := by rintro rfl; exact (han χ).analyticOrderAt_eq_zero.mp h h0
      change (0 : WithTop ℤ) < ((n : ℤ) : WithTop ℤ); exact_mod_cast Nat.pos_of_ne_zero hn0
  have hsum_pos : (0 : WithTop ℤ) <
      meromorphicOrderAt (f χ) s + ∑ ρ ∈ Finset.univ.erase χ, meromorphicOrderAt (f ρ) s := by
    cases ha : meromorphicOrderAt (f χ) s with
    | top => simp
    | coe a =>
      cases hb : ∑ ρ ∈ Finset.univ.erase χ, meromorphicOrderAt (f ρ) s with
      | top => simp
      | coe b => rw [ha] at hχ_pos; rw [hb] at hnonneg; norm_cast at hχ_pos hnonneg ⊢; omega
  exact hsum_pos.ne hord

/-- For any totally odd character `χ` and any odd positive integer `k ≥ 1`, `L(χ, 1 - k) ≠ 0`. -/
theorem heckeLContinued_one_sub_ne_zero_of_odd {χ : (H ≃ₐ[F] H) →* ℂˣ}
    (hχ_odd : χ (cmConjAut F H) = -1) {k : ℕ} (hk : Odd k) :
    New.Tower.heckeLContinued (galCharToHecke F H χ) (galCharToHecke_isFiniteOrder F H χ)
      (1 - (k : ℂ)) ≠ 0 := by
  obtain ⟨m, rfl⟩ := hk
  by_cases hm : m = 0
  · subst hm; simpa using heckeLContinued_zero_ne_zero_of_odd hχ_odd
  have hχ1 : χ ≠ 1 := fun h ↦ by
    have := congrArg Units.val hχ_odd; rw [h] at this; norm_num at this
  let hfin := galCharToHecke_isFiniteOrder F H χ
  let χa := New.Tower.toAlpogeHecke (galCharToHecke F H χ) hfin
  have hχa_inv : χa⁻¹ = New.Tower.toAlpogeHecke (galCharToHecke F H χ⁻¹)
      (galCharToHecke_isFiniteOrder F H χ⁻¹) := by
    ext c
    change (((χa c)⁻¹ : Circle) : ℂ) = _
    rw [Circle.coe_inv_eq_conj, New.Tower.coe_toAlpogeHecke_apply, New.Tower.coe_toAlpogeHecke_apply]
    change (starRingEnd ℂ) (χ (ideleClassArtinMap F H (New.Tower.alpogeIdeleClassEquiv F c)) : ℂ) =
      ((χ⁻¹) (ideleClassArtinMap F H (New.Tower.alpogeIdeleClassEquiv F c)) : ℂ)
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
    exact (Complex.inv_eq_conj (New.Tower.norm_eq_one_of_isFiniteOrder hfin _)).symm
  have hparams (w : InfinitePlace F) : (1, (0 : ℝ)) = χa.infiniteParams w := by
    have hw : w.IsReal := NumberField.IsTotallyReal.isReal w
    refine χa.infiniteParams_unique w (fun _ ↦ ⟨by norm_num, by norm_num⟩) fun a ↦ ?_
    simp only [zpow_one, ofReal_zero, zero_mul, cpow_zero, mul_one]
    have hι : InfinitePlace.Completion.extensionEmbedding w (a : w.Completion) =
        ((InfinitePlace.Completion.extensionEmbeddingOfIsReal hw (a : w.Completion) : ℝ) : ℂ) :=
      (InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hw _).symm
    have hn : ‖(a : w.Completion)‖ =
        |InfinitePlace.Completion.extensionEmbeddingOfIsReal hw (a : w.Completion)| :=
      ((InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hw).norm_map_of_map_zero
        (map_zero _) _).symm
    have hr0 : InfinitePlace.Completion.extensionEmbeddingOfIsReal hw (a : w.Completion) ≠ 0 :=
      (map_ne_zero_iff _ (InfinitePlace.Completion.extensionEmbeddingOfIsReal hw).injective).mpr a.ne_zero
    rw [hι, hn]
    change (χ (ideleClassArtinMap F H (IdeleClassGroup.ofCompletion (𝓞 F) F w a)) : ℂ) = _
    rcases lt_or_gt_of_ne hr0 with hneg | hpos
    · rw [ideleClassArtinMap_ofCompletion_of_neg w hneg, hχ_odd, Units.val_neg, Units.val_one,
        abs_of_neg hneg, ofReal_neg, div_neg, div_self (ofReal_ne_zero.mpr hr0)]
    · rw [ideleClassArtinMap_ofCompletion_of_pos w hpos, map_one, Units.val_one,
        abs_of_pos hpos, div_self (ofReal_ne_zero.mpr hr0)]
  set s : ℂ := 1 - ((2 * m + 1 : ℕ) : ℂ)
  have hγs : χa.gammaFactor s ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun w _ ↦ ?_
    have hw : w.IsReal := NumberField.IsTotallyReal.isReal w
    have hwt : χa.infiniteWeight w = 1 := by change (χa.infiniteParams w).1 = 1; rw [← hparams w]
    have htau : χa.infiniteTau w = 0 := by change (χa.infiniteParams w).2 = 0; rw [← hparams w]
    rw [GroundTheory.Global.HeckeCharacter.infiniteGamma, ite_eq_left hw, htau, hwt]
    simp only [ofReal_zero, zero_mul, add_zero, Int.cast_one, Complex.Gammaℝ_def]
    refine mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero)))
      (Complex.Gamma_ne_zero fun n hn ↦ ?_)
    have hre := congrArg Complex.re hn
    simp only [s, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, add_re, sub_re,
      one_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero, div_ofNat_re,
      neg_re] at hre
    have hint : (1 : ℝ) - 2 * (m : ℝ) = -2 * (n : ℝ) := by linarith
    have hint' : (1 : ℤ) - 2 * (m : ℤ) = -2 * (n : ℤ) := by exact_mod_cast hint
    omega
  have h1s : 1 - s = ((2 * m + 1 : ℕ) : ℂ) := by dsimp only [s]; ring
  have hre_pos : 0 < (1 - s).re := by rw [h1s]; norm_cast; omega
  have hγ1s : χa⁻¹.gammaFactor (1 - s) ≠ 0 := χa⁻¹.gammaFactor_ne_zero hre_pos
  have hfe := χa.continuedLFunction_functional_equation hγs hγ1s
  have hL_ne : χa⁻¹.continuedLFunction (1 - s) ≠ 0 := by
    rw [hχa_inv, h1s]
    exact heckeLContinued_ne_zero_of_one_le_re (by norm_cast; omega) (by norm_cast; omega)
  have hrhs_ne : χa.rootNumber *
      ((χa.discrNormConductor : ℂ) ^ ((1 - s) / 2) * χa⁻¹.gammaFactor (1 - s) *
        χa⁻¹.continuedLFunction (1 - s)) ≠ 0 :=
    mul_ne_zero (left_ne_zero_of_mul_eq_one χa.rootNumber_mul_rootNumber_inv)
      (mul_ne_zero (mul_ne_zero (χa.discrNormConductor_cpow_ne_zero _) hγ1s) hL_ne)
  intro h0
  change χa.continuedLFunction s = 0 at h0
  rw [h0, mul_zero] at hfe
  exact hrhs_ne hfe.symm

end ParityAndLValues

end Lib.HilbertModularForms.Silliman
