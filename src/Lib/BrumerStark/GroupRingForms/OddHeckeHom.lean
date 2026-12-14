module

public import Lib.BrumerStark.GroupRingForms.Conductor
public import Lib.BrumerStark.GroupRingForms.OddCongruence
public import Lib.BrumerStark.GroupRingForms.OddHeckeHomHelper
public import Lib.BrumerStark.GroupRingForms.OddRingProps
public import Lib.BrumerStark.GroupRingForms.OrdinaryAlgebra
public import Lib.BrumerStark.GroupRingForms.QExpPrinciple
public import Lib.BrumerStark.Interface.HilbertModularFormInterface
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Odd-`ℓ` Hecke algebra homomorphism and `EisensteinCongruenceDatum` (DK Lemma 8.22, Thm 8.23)

Constructs the Eisenstein homomorphism `φ : 𝕋̃_𝔐 ↠ W` and assembles `EisensteinCongruenceDatum`
for every situation of `EisensteinCongruenceProp` given `SillimanHMFProp`:
* `heckeAlgebraOn_preserves_coeffModEq`: every element of `heckeAlgebraOn` preserves `CoeffModEq J`.
* `heckeCoeffAnnIdeal`: the ideal `I_ann = {t ∈ 𝕋̃_glob | t F_k ≡ 0 (mod x Θ^#)}` realizing
  `W = 𝕋̃_glob ⧸ I_ann` (DK Thm 8.23).
* `eisensteinCongruence_of_silliman : SillimanHMFProp → EisensteinCongruenceProp`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Lib.Iwasawa
  Lib.HilbertModularForms
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra nonZeroDivisors IsMulCommutative

namespace Lib.BrumerStark

section OddHeckeHom

variable {F : Type} [Field F] [NumberField F]

private lemma heckeQSubPsiProd_empty {A : Type} [CommRing A] (k : ℤ) (𝔠 𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (ψ' : NarrowRayClassGroup 𝔫 →* Aˣ) :
    heckeQSubPsiProd (F := F) k 𝔠 𝔫 ψ ψ' ∅ = 1 :=
  Finset.noncommProd_empty _ _

private lemma heckeQSubPsiProd_insert [DecidableEq (HeightOneSpectrum (𝓞 F))]
    {A : Type} [CommRing A] (k : ℤ) (𝔠 𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) (ψ' : NarrowRayClassGroup 𝔫 →* Aˣ)
    {v : HeightOneSpectrum (𝓞 F)} {S : Finset (HeightOneSpectrum (𝓞 F))} (hv : v ∉ S) :
    heckeQSubPsiProd (F := F) k 𝔠 𝔫 ψ ψ' (insert v S) =
      (heckeQ k 𝔫 ψ' (primeIdeal0 v) - charOnIdeal ψ v.asIdeal • LinearMap.id) *
        heckeQSubPsiProd k 𝔠 𝔫 ψ ψ' S :=
  Finset.noncommProd_insert_of_notMem S v _ _ hv

private theorem heckeQ_preserves_coeffModEq {R : Type} [CommRing R] (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* Rˣ) (v : HeightOneSpectrum (𝓞 F)) (J : Ideal R)
    {c : QExpansion F R} (hc : QExpansion.CoeffModEq J c 0) :
    QExpansion.CoeffModEq J (heckeQ k 𝔫 ψ (primeIdeal0 v) c) 0 := by
  intro 𝔪
  have h1 : c.coeff (𝔪 * primeIdeal0 v) ∈ J := by
    simpa [QExpansion.coeff] using hc (𝔪 * primeIdeal0 v)
  have h2 : c.coeff (idealDiv 𝔪 (primeIdeal0 v)) ∈ J := by
    simpa [QExpansion.coeff] using hc (idealDiv 𝔪 (primeIdeal0 v))
  simp only [heckeQ, LinearMap.coe_mk, AddHom.coe_mk, QExpansion.coeff, Prod.fst_zero,
    Pi.zero_apply, sub_zero]
  refine J.add_mem h1 ?_
  split_ifs
  · exact J.mul_mem_left _ h2
  · exact J.zero_mem

/-- Every element `t` of `heckeAlgebraOn k 𝔫 ψ S M hM` preserves `QExpansion.CoeffModEq J · 0`
(vanishing of all non-constant Fourier coefficients modulo any ideal `J` of `R`).

Proof sketch: induct on `t.2` via `Algebra.adjoin_induction`. For each generator `heckeQ k 𝔫 ψ
(primeIdeal0 v)`, both terms in `(heckeQ ... f).coeff 𝔪` are linear combinations of coefficients of
`f`, hence lie in `J` whenever all coefficients of `f` lie in `J`; scalars, sums, and products
likewise preserve `CoeffModEq J · 0`. -/
theorem heckeAlgebraOn_preserves_coeffModEq {R : Type} [CommRing R] (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* Rˣ) (S : Set (HeightOneSpectrum (𝓞 F)))
    (M : Submodule R (QExpansion F R))
    (hM : ∀ v ∈ S, ∀ c ∈ M, heckeQ k 𝔫 ψ (primeIdeal0 v) c ∈ M)
    (J : Ideal R) (t : heckeAlgebraOn k 𝔫 ψ S M hM) {f : M}
    (hf : QExpansion.CoeffModEq J f.1 0) :
    QExpansion.CoeffModEq J (t.1 f).1 0 := by
  have hind : ∀ g ∈ heckeAlgebraOn k 𝔫 ψ S M hM, ∀ {c : M},
      QExpansion.CoeffModEq J c.1 0 → QExpansion.CoeffModEq J (g c).1 0 := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem _ hx =>
      rcases hx with ⟨v, rfl⟩
      intro c hc
      exact heckeQ_preserves_coeffModEq k 𝔫 ψ v.1 J hc
    | algebraMap r =>
      intro c hc 𝔪
      have hc' : c.1.coeff 𝔪 ∈ J := by simpa [QExpansion.coeff] using hc 𝔪
      simpa [Algebra.algebraMap_eq_smul_one, QExpansion.coeff] using J.mul_mem_left r hc'
    | add x y _ _ ihx ihy =>
      intro c hc 𝔪
      have hx : (x c).1.coeff 𝔪 ∈ J := by simpa [QExpansion.coeff] using ihx hc 𝔪
      have hy : (y c).1.coeff 𝔪 ∈ J := by simpa [QExpansion.coeff] using ihy hc 𝔪
      simpa [QExpansion.coeff] using J.add_mem hx hy
    | mul x y _ _ ihx ihy =>
      intro c hc
      exact ihx (ihy hc)
  exact hind t.1 t.2 hf

/-- The annihilator ideal `{t ∈ 𝕋̃ | QExpansion.CoeffModEq J (t F_k) 0}` of the mod-`J` Fourier
coefficients of a cusp form `F_k ∈ M` inside the commutative Hecke algebra `𝕋̃ = heckeAlgebraOn`. -/
def heckeCoeffAnnIdeal {R : Type} [CommRing R] (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* Rˣ) (S : Set (HeightOneSpectrum (𝓞 F)))
    (M : Submodule R (QExpansion F R))
    (hM : ∀ v ∈ S, ∀ c ∈ M, heckeQ k 𝔫 ψ (primeIdeal0 v) c ∈ M)
    (J : Ideal R) (Fk : M) :
    letI : CommRing (heckeAlgebraOn k 𝔫 ψ S M hM) := commRing_heckeAlgebraOn k 𝔫 ψ S M hM
    Ideal (heckeAlgebraOn k 𝔫 ψ S M hM) :=
  letI : CommRing (heckeAlgebraOn k 𝔫 ψ S M hM) := commRing_heckeAlgebraOn k 𝔫 ψ S M hM
  { carrier := {t | QExpansion.CoeffModEq J (t.1 Fk).1 0}
    add_mem' := fun {a b} ha hb 𝔪 ↦ by
      have h := J.add_mem (ha 𝔪) (hb 𝔪)
      simpa [QExpansion.coeff] using h
    zero_mem' := fun 𝔪 ↦ by simp [QExpansion.coeff]
    smul_mem' := fun s {t} ht ↦
      heckeAlgebraOn_preserves_coeffModEq k 𝔫 ψ S M hM J s ht }

/-- Assembly of `EisensteinCongruenceDatum` for a fixed `OddHMFSetup` with exact-support conductor
and non-unit `S.Θ`, given `SillimanHMFProp`.

Proof sketch:
1. Obtain `(k, hk, hk_cong, x, hx_nzd, Fk, hFk, hT_cong, hU_cong, hscal, hU_det)` from
   `exists_odd_ordinary_cuspForm`.
2. Let `M := oddOrdCuspForms S h𝔠 (by omega)` (`hM` from `heckeQ_mem_ordCuspFormsOverChar` +
   `complex_separates_oddR`), `Sgood := {w | w ∉ S.D.T ∧ (ℓ : 𝓞 F) ∉ w.asIdeal}`,
   `Sord := primesDividing F ℓ`, and `𝕋̃_glob := heckeAlgebraOn k (oddFullLevel S) (oddFullChar S)
   (Sgood ∪ Sord) M hM` (with `CommRing` from `commRing_heckeAlgebraOn`).
3. `IsReduced 𝕋̃_glob` from `hRedOdd` + `heckeQProd_bijOn_ordCuspFormsOverChar`; `Module.Finite S.O
   𝕋̃_glob` from `moduleFinite_heckeAlgebraOn` + `moduleFinite_oddR_O`; `Module.IsTorsionFree S.O
   𝕋̃_glob` from `isTorsionFree_heckeAlgebraOn` + `isTorsionFree_oddR_O`.
4. Let `J := Ideal.span {x * S.Θ}`, `I_ann := heckeCoeffAnnIdeal ... J ⟨Fk, hFk⟩`,
   `W := 𝕋̃_glob ⧸ I_ann`, `φ_glob := Ideal.Quotient.mkₐ S.R I_ann`.
5. Define `𝕋_glob ≤ 𝕋̃_glob` as `Algebra.adjoin S.R` of `{T v | v ∈ Sgood} ∪ {U v | v ∈ S.Sram}`.
   By `hT_cong` and `hU_cong`, `φ_glob` maps `𝕋_glob` into `Set.range (algebraMap S.R W)`, and by
   `hscal`, `RingHom.ker (algebraMap S.R W) = J`.
6. Since `¬ IsUnit S.Θ`, `S.R` is nontrivial local (`isLocalRing_oddR`) and `J ≠ ⊤`, so
   `Set.range (algebraMap S.R W) ≃ₐ[S.R] S.R ⧸ J` is a local ring. Pull back its maximal ideal
   along `φ_glob|_{𝕋_glob}` to get a maximal ideal `𝔐` of `𝕋_glob`.
7. Let `e := idempotentAtMaximal ℓ 𝔐 h𝔐 ∈ 𝕋_glob` and `e_tilde := e.1 ∈ 𝕋̃_glob`. Set
   `Ttilde := idempotentFactor e_tilde` and `Tsub := Subalgebra.range (𝕋_glob → Ttilde)`.
   By `isReduced_and_torsionFree_idempotentFactor` and `isLocalRing_and_complete_idempotentFactor`,
   `Ttilde` is reduced, finite, `S.O`-torsion-free, and `Tsub ≃ₐ[S.R] idempotentFactor e` is a
   complete local ring. By `map_idempotent_eq_one_of_isLocalRing`, `φ_glob e_tilde = 1`, so
   `φ_glob` descends to `φ : Ttilde →ₐ[S.R] W` with all required properties (`U_detects` from
   `hU_det`). -/
theorem nonempty_eisensteinCongruenceDatum_of_setup {ℓ : ℕ} [Fact ℓ.Prime]
    {H : Type} [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H] {C : BaseFieldClass} (hC : C.pred F)
    (S : OddHMFSetup ℓ F H)
    (h𝔠 : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ S.𝔠.1 ↔ v ∈ S.Sram)
    (hΘ_not_unit : ¬ IsUnit S.Θ) (hSill : SillimanHMFFor C) (m : ℕ) :
    Nonempty (EisensteinCongruenceDatum ℓ F H S.D S.Sram S.O S.G' S.χ
      (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))
        (chiComponent S.O (H ≃ₐ[F] H) S.G' S.χ) S.Θ_sharp) m) := by
  classical
  have : Nontrivial S.R := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hΘ_not_unit (isUnit_of_subsingleton S.Θ)
  have : Module.Finite ℤ_[ℓ] S.R := moduleFinite_oddR_padicInt S
  have : IsNoetherianRing S.R := isNoetherianRing_of_finite_padicInt (p := ℓ) S.R
  have : IsAdicComplete (Ideal.span {(ℓ : S.R)}) S.R :=
    isAdicComplete_span_prime_of_finite (p := ℓ) S.R
  have : Finite (S.R ⧸ Ideal.span {(ℓ : S.R)}) := finite_quot_span_prime_of_finite (p := ℓ) S.R
  have : IsLocalRing S.R := isLocalRing_oddR S
  have : Module.IsTorsionFree S.O S.R := isTorsionFree_oddR_O S
  have : Module.Finite S.O S.R := moduleFinite_oddR_O S
  rcases hSill with ⟨hFull, h1, h2, _, _, hRedOdd, _⟩
  obtain ⟨k, hk, hk_cong, x, hx_nzd, Fk, hFk, hT_cong, hU_cong, hscal, hU_det⟩ :=
    exists_odd_ordinary_cuspForm S h𝔠 hC h1 h2 m
  let Sgood : Set (HeightOneSpectrum (𝓞 F)) := {w | w ∉ S.D.T ∧ (ℓ : 𝓞 F) ∉ w.asIdeal}
  let Sord : Finset (HeightOneSpectrum (𝓞 F)) := primesDividing F ℓ
  let M : Submodule S.R (QExpansion F S.R) := oddOrdCuspForms S h𝔠 (k := (k : ℤ)) (by omega)
  have hM : ∀ v ∈ Sgood ∪ (Sord : Set (HeightOneSpectrum (𝓞 F))), ∀ c ∈ M,
      heckeQ (k : ℤ) (oddFullLevel S) (oddFullChar S) (primeIdeal0 v) c ∈ M := fun v _ _ hc ↦
    heckeQ_mem_ordCuspFormsOverChar S.P (Ideal.span {(ℓ : S.R)}) (by omega) (oddFullLevel S)
      (oddFullChar S) Sord (primesDividing_dvd_oddFullLevel S h𝔠)
      (hFull F hC S.P (k : ℤ) (by omega) (oddFullLevel S)).2 (complex_separates_oddR S) v hc
  have hM_le : M ≤ cuspFormsOverChar S.P (k : ℤ) (oddFullLevel S) S.R (oddFullChar S) := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  have : Module.Finite S.R M :=
    Module.Finite.of_injective (Submodule.inclusion hM_le) (Submodule.inclusion_injective hM_le)
  let Ttilde_glob := heckeAlgebraOn (k : ℤ) (oddFullLevel S) (oddFullChar S)
    (Sgood ∪ (Sord : Set (HeightOneSpectrum (𝓞 F)))) M hM
  let _instCR : CommRing Ttilde_glob := commRing_heckeAlgebraOn (k : ℤ) (oddFullLevel S)
    (oddFullChar S) (Sgood ∪ (Sord : Set (HeightOneSpectrum (𝓞 F)))) M hM
  let _instAlgO : Algebra S.O Ttilde_glob := Algebra.compHom Ttilde_glob (algebraMap S.O S.R)
  have : IsScalarTower S.O S.R Ttilde_glob := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hRed_glob : IsReduced Ttilde_glob :=
    hRedOdd ℓ F H hC S (oddPprime S) (fun v hv ↦ (mem_oddPprime S v).mp hv |>.1) .oneP
      (k : ℤ) (by omega) Sord (fun _ ↦ mem_primesDividing) M hM_le hM
      (heckeQProd_bijOn_ordCuspFormsOverChar S.P (Ideal.span {(ℓ : S.R)}) (by omega)
        (oddFullLevel S) (oddFullChar S) Sord (primesDividing_dvd_oddFullLevel S h𝔠))
  have : Module.Finite S.R Ttilde_glob := moduleFinite_heckeAlgebraOn (k : ℤ) (oddFullLevel S)
    (oddFullChar S) (Sgood ∪ (Sord : Set (HeightOneSpectrum (𝓞 F)))) M hM
  have : Module.Finite S.O Ttilde_glob := Module.Finite.trans S.R Ttilde_glob
  have hTF_glob : Module.IsTorsionFree S.O Ttilde_glob :=
    isTorsionFree_heckeAlgebraOn (O := S.O) (R := S.R) (k : ℤ) (oddFullLevel S) (oddFullChar S)
      (Sgood ∪ (Sord : Set (HeightOneSpectrum (𝓞 F)))) M hM
  have hSram_Sord : ∀ v ∈ S.Sram, v ∈ Sord := fun v hv ↦
    mem_primesDividing.mpr (by_contra fun h ↦ (S.hSram v).mp hv (S.D.hram v h))
  have hPp_Sord : ∀ v ∈ oddPprime S, v ∈ Sord := fun v hv ↦
    mem_primesDividing.mpr ((mem_oddPprime S v).mp hv).1
  let H_glob : HeightOneSpectrum (𝓞 F) → Ttilde_glob := fun v ↦
    if hv : v ∈ Sgood ∪ (Sord : Set (HeightOneSpectrum (𝓞 F))) then
      ⟨(heckeQ (k : ℤ) (oddFullLevel S) (oddFullChar S) (primeIdeal0 v)).restrict (hM v hv),
        Algebra.subset_adjoin ⟨⟨v, hv⟩, rfl⟩⟩
    else 0
  let J : Ideal S.R := Ideal.span {x * S.Θ}
  have hJ_ne_top : J ≠ ⊤ := by
    intro htop
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
    obtain ⟨r, hr⟩ := htop
    exact hΘ_not_unit (isUnit_iff_exists_inv.mpr ⟨x * r, by linear_combination -hr⟩)
  let I_ann : Ideal Ttilde_glob := heckeCoeffAnnIdeal (k : ℤ) (oddFullLevel S) (oddFullChar S)
    (Sgood ∪ (Sord : Set (HeightOneSpectrum (𝓞 F)))) M hM J ⟨Fk, hFk⟩
  refine ⟨assembleDatumFromHecke S hk hk_cong hx_nzd hJ_ne_top hRed_glob hTF_glob H_glob I_ann ?_ ?_ ?_ ?_⟩
  · ext r
    change Ideal.Quotient.mk I_ann (algebraMap S.R Ttilde_glob r) = 0 ↔ r ∈ J
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine ⟨fun hr ↦ hscal r fun 𝔪 ↦ ?_, fun hr 𝔪 ↦ ?_⟩
    · have h1 := hr 𝔪
      simp only [QExpansion.coeff, Prod.fst_zero, Pi.zero_apply, sub_zero] at h1 ⊢
      exact h1
    · simp only [QExpansion.coeff, Prod.fst_zero, Pi.zero_apply, sub_zero]
      exact J.mul_mem_right _ hr
  · intro v hvT hvℓ
    have hv : v ∈ Sgood ∪ (Sord : Set (HeightOneSpectrum (𝓞 F))) := Or.inl ⟨hvT, hvℓ⟩
    rw [← AlgHom.commutes (Ideal.Quotient.mkₐ S.R I_ann), ← sub_eq_zero, ← map_sub]
    change Ideal.Quotient.mk I_ann _ = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    intro 𝔪
    have hH : ((H_glob v).1 ⟨Fk, hFk⟩).1 =
        heckeQ (k : ℤ) (oddFullLevel S) (oddFullChar S) (primeIdeal0 v) Fk := by
      dsimp only [H_glob]; split_ifs; rfl
    simp only [QExpansion.coeff, Prod.fst_zero, Pi.zero_apply, sub_zero]
    change ((H_glob v).1 ⟨Fk, hFk⟩).1.1 𝔪 -
      (((Ideal.absNorm v.asIdeal : S.R) ^ (k - 1) + diamondChar F H S.R v) • Fk).1 𝔪 ∈ J
    rw [hH]
    exact hT_cong v hvT hvℓ 𝔪
  · intro v hv_ram
    have hv : v ∈ Sgood ∪ (Sord : Set (HeightOneSpectrum (𝓞 F))) := Or.inr (hSram_Sord v hv_ram)
    rw [← map_one (Ideal.Quotient.mkₐ S.R I_ann), ← sub_eq_zero, ← map_sub]
    change Ideal.Quotient.mk I_ann _ = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    intro 𝔪
    have hH : ((H_glob v).1 ⟨Fk, hFk⟩).1 =
        heckeQ (k : ℤ) (oddFullLevel S) (oddFullChar S) (primeIdeal0 v) Fk := by
      dsimp only [H_glob]; split_ifs; rfl
    simp only [QExpansion.coeff, Prod.fst_zero, Pi.zero_apply, sub_zero]
    change ((H_glob v).1 ⟨Fk, hFk⟩).1.1 𝔪 - Fk.1 𝔪 ∈ J
    rw [hH]
    exact hU_cong v hv_ram 𝔪
  · intro y hy_mem
    have hprod_eq : ∀ (A : Finset (HeightOneSpectrum (𝓞 F))), (∀ v ∈ A, v ∈ oddPprime S) →
        ((∏ v ∈ A, (H_glob v - algebraMap S.R Ttilde_glob (diamondChar F H S.R v))).1 ⟨Fk, hFk⟩).1 =
          heckeQSubPsiProd k S.𝔠 (oddFullLevel S) S.ψ (oddFullChar S) A Fk := by
      intro A hA
      induction A using Finset.induction_on with
      | empty =>
        rw [heckeQSubPsiProd_empty]
        rfl
      | @insert v A hv ih =>
        have hv_pp : v ∈ oddPprime S := hA v (Finset.mem_insert_self v A)
        have hv_ord : v ∈ Sgood ∪ (Sord : Set (HeightOneSpectrum (𝓞 F))) :=
          Or.inr (hPp_Sord v hv_pp)
        have hv_c : ¬ v.asIdeal ∣ S.𝔠.1 := fun hd ↦
          ((mem_oddPprime S v).mp hv_pp).2 ((h𝔠 v).mp hd)
        have hchar : charOnIdeal S.ψ v.asIdeal = diamondChar F H S.R v :=
          charOnIdeal_canonicalHMFChar S.hadm S.R hv_c
        rw [Finset.prod_insert hv, heckeQSubPsiProd_insert k S.𝔠 (oddFullLevel S) S.ψ
          (oddFullChar S) hv]
        have hstep : ∀ d : M, ((H_glob v - algebraMap S.R Ttilde_glob (diamondChar F H S.R v)).1 d).1 =
            (heckeQ (k : ℤ) (oddFullLevel S) (oddFullChar S) (primeIdeal0 v) -
              charOnIdeal S.ψ v.asIdeal • (LinearMap.id : Module.End S.R (QExpansion F S.R))) d.1 :=
          fun d ↦ by
            have hH : ((H_glob v).1 d).1 =
                heckeQ (k : ℤ) (oddFullLevel S) (oddFullChar S) (primeIdeal0 v) d.1 := by
              dsimp only [H_glob]; split_ifs; rfl
            change ((H_glob v).1 d).1 - (diamondChar F H S.R v • d.1) = _
            rw [hH, ← hchar]
            rfl
        have hrest := ih fun w hw ↦ hA w (Finset.mem_insert_of_mem hw)
        change ((H_glob v - algebraMap S.R Ttilde_glob (diamondChar F H S.R v)).1
          ((∏ w ∈ A, (H_glob w - algebraMap S.R Ttilde_glob (diamondChar F H S.R w))).1 ⟨Fk, hFk⟩)).1 = _
        rw [hstep, mul_apply_eq_comp]
        congr 1
    refine hU_det y fun 𝔪 ↦ ?_
    have h1 := hy_mem 𝔪
    have hcomm : (∏ v ∈ oddPprime S, (H_glob v - algebraMap S.R Ttilde_glob (diamondChar F H S.R v))) *
        algebraMap S.R Ttilde_glob y =
        algebraMap S.R Ttilde_glob y *
          (∏ v ∈ oddPprime S, (H_glob v - algebraMap S.R Ttilde_glob (diamondChar F H S.R v))) :=
      mul_comm _ _
    rw [hcomm] at h1
    have h2 : ((algebraMap S.R Ttilde_glob y *
        ∏ v ∈ oddPprime S, (H_glob v - algebraMap S.R Ttilde_glob (diamondChar F H S.R v))).1
        ⟨Fk, hFk⟩).1 =
        y • heckeQSubPsiProd k S.𝔠 (oddFullLevel S) S.ψ (oddFullChar S) (oddPprime S) Fk := by
      have hprod := hprod_eq (oddPprime S) (fun _ h ↦ h)
      change ((algebraMap S.R Ttilde_glob y).1
        ((∏ v ∈ oddPprime S, (H_glob v - algebraMap S.R Ttilde_glob (diamondChar F H S.R v))).1 ⟨Fk, hFk⟩)).1 = _
      change y • ((∏ v ∈ oddPprime S, (H_glob v - algebraMap S.R Ttilde_glob (diamondChar F H S.R v))).1 ⟨Fk, hFk⟩).1 = _
      rw [hprod]
    simp only [QExpansion.coeff, Prod.fst_zero, Pi.zero_apply, sub_zero] at h1 ⊢
    change (y • heckeQSubPsiProd (↑k) S.𝔠 (oddFullLevel S) S.ψ (oddFullChar S) (oddPprime S) Fk).1 𝔪 ∈ J
    rw [← h2]
    exact h1

/-- **DK Theorem 8.23 (`T-GRF` odd output)** restricted to an extension-closed base-field class
`C`: `SillimanHMFFor C` implies `EisensteinCongruenceFor C`. -/
theorem eisensteinCongruenceFor_of_silliman (C : BaseFieldClass) :
    SillimanHMFFor C → EisensteinCongruenceFor C := by
  intro hSill ℓ _ F H _ _ _ _ _ _ _ _ hC D Sram hSram O _ _ _ _ _ G' hG'_cop hG'_idx χ hχ_f hχ_odd
    Θ_sharp hΘ hΘ_nu m
  obtain ⟨P⟩ := (inferInstance : Nonempty (PolarizationData F))
  obtain ⟨𝔠, hadm, h𝔠⟩ := exists_admissible_modulus_exact (F := F) (H := H) Sram
    (fun v hv ↦ by simpa [hSram v] using hv)
  let S : OddHMFSetup ℓ F H :=
    { D := D
      Sram := Sram
      hSram := hSram
      O := O
      finiteO := inferInstance
      G' := G'
      hG'_coprime := hG'_cop
      hG'_index := hG'_idx
      χ := χ
      hχ_faithful := hχ_f
      hχ_odd := hχ_odd
      Θ_sharp := Θ_sharp
      hΘ := hΘ
      P := P
      𝔠 := 𝔠
      hadm := hadm
      h𝔠 := fun v hv ↦ (h𝔠 v).mp hv }
  exact nonempty_eisensteinCongruenceDatum_of_setup hC S h𝔠 hΘ_nu hSill m

/-- **DK Theorem 8.23 (`T-GRF` odd output)**: Contract `#7` (`SillimanHMFProp`) implies Contract
`#4-odd` (`EisensteinCongruenceProp`). -/
theorem eisensteinCongruence_of_silliman : SillimanHMFProp → EisensteinCongruenceProp :=
  fun hSill ↦ eisensteinCongruenceFor_all_iff.mp
    (eisensteinCongruenceFor_of_silliman .all (sillimanHMFFor_all_iff.mpr hSill))

end OddHeckeHom

end Lib.BrumerStark
