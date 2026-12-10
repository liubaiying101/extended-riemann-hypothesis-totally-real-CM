module

public import Lib.HilbertGalois.Quaternion.SplitQuadExtensionBase
public import Lib.HilbertModularForms.Analytic.Forms
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Galois involution `σ` and twisted-norm odd-det vanishing on `F₀ = F(√d)`

Generalizes `Rational.SigmaAction` and `Rational.TwistedBergman`
from `ℚ(√d)/ℚ` to `F₀ = F(√d)/F` for arbitrary totally real `F ⊆ New.Ω`, defining `quadSigmaAction`,
`quadTwistedNormGL2`, and proving preservation of `CuspFormsChar`, Hecke intertwining, and
vanishing of twisted-central and twisted-parabolic orbits under odd `v_{w₁}(det N_σ(γ))`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- Action of `quadExtGalAut F d` on infinite places of `F₀ = quadExtField F d`. -/
def quadSigmaInfPlace (d : ℕ) (w : InfinitePlace (quadExtField F d)) :
    InfinitePlace (quadExtField F d) :=
  InfinitePlace.mk (w.embedding.comp (quadExtGalAut F d).toRingHom)

/-- Galois involution `σ` on `HilbertHalfSpace (quadExtField F d)`. -/
def quadSigmaHalfSpace (d : ℕ) (z : HilbertHalfSpace (quadExtField F d)) :
    HilbertHalfSpace (quadExtField F d) :=
  fun w ↦ z (quadSigmaInfPlace F d w)

/-- Galois involution `σ` on `New.𝔸f (quadExtField F d)` and `GL₂(𝔸ᶠ_{F₀})`. -/
def quadSigmaAdele (d : ℕ) :
    New.𝔸f (quadExtField F d) →+* New.𝔸f (quadExtField F d) :=
  New.adeleMap (quadExtGalAut F d).toRingHom

def quadSigmaGL2Adele (d : ℕ) :
    GL (Fin 2) (New.𝔸f (quadExtField F d)) →* GL (Fin 2) (New.𝔸f (quadExtField F d)) :=
  Matrix.GeneralLinearGroup.map (quadSigmaAdele F d)

/-- Galois involution `σ` on `GL₂(F₀)`. -/
def quadSigmaGL2 (d : ℕ) :
    GL (Fin 2) (quadExtField F d) →* GL (Fin 2) (quadExtField F d) :=
  Matrix.GeneralLinearGroup.map (quadExtGalAut F d).toRingHom

/-- Linear action `(σ f)(z, g) = f(σ z, σ g)` on `AdelicFn (quadExtField F d)`. -/
def quadSigmaAction (d : ℕ) :
    AdelicFn (quadExtField F d) →ₗ[ℂ] AdelicFn (quadExtField F d) where
  toFun f z g := f (quadSigmaHalfSpace F d z) (quadSigmaGL2Adele F d g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Twisted norm `N_σ(γ) = γ · σ(γ)` on `GL₂(F₀)` and twisted-central/parabolic predicates. -/
def quadTwistedNormGL2 (d : ℕ) (γ : GL (Fin 2) (quadExtField F d)) :
    GL (Fin 2) (quadExtField F d) :=
  γ * quadSigmaGL2 F d γ

def IsQuadTwistedCentral (d : ℕ) (γ : GL (Fin 2) (quadExtField F d)) : Prop :=
  ∃ c : (quadExtField F d)ˣ, quadTwistedNormGL2 F d γ = Matrix.GeneralLinearGroup.scalar (Fin 2) c

def IsQuadTwistedParabolic (d : ℕ) (γ : GL (Fin 2) (quadExtField F d)) : Prop :=
  (Matrix.trace (quadTwistedNormGL2 F d γ :
      Matrix (Fin 2) (Fin 2) (quadExtField F d))) ^ 2 =
    4 * ((quadTwistedNormGL2 F d γ).det : quadExtField F d) ∧ ¬ IsQuadTwistedCentral F d γ

omit [NumberField F] in
lemma isIntegral_quadSqrt (d : ℕ) : IsIntegral F (Rational.realQuadSqrt d) :=
  ⟨Polynomial.X ^ 2 - Polynomial.C (d : F), Polynomial.monic_X_pow_sub_C _ two_ne_zero, by
    simp [Rational.realQuadSqrt_sq]⟩

omit [NumberField F] in
lemma quadExtGalAut_sq {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (x : quadExtField F d) : quadExtGalAut F d (quadExtGalAut F d x) = x := by
  let σ := quadExtGalAut F d
  let pb : PowerBasis F (quadExtField F d) :=
    IntermediateField.adjoin.powerBasis (isIntegral_quadSqrt F d)
  exact congrArg (· x) (pb.algHom_ext (f := σ.toAlgHom.comp σ.toAlgHom) (g := AlgHom.id F _)
    (by erw [AlgHom.comp_apply, hσ, map_neg, hσ, neg_neg]; rfl))

omit [NumberField F] in
lemma quadSigmaInfPlace_involutive {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : InfinitePlace (quadExtField F d)) :
    quadSigmaInfPlace F d (quadSigmaInfPlace F d w) = w := by
  ext x; dsimp only [quadSigmaInfPlace]
  simp only [InfinitePlace.apply, RingHom.comp_apply]
  rw [InfinitePlace.norm_embedding_eq, InfinitePlace.apply, RingHom.comp_apply,
    InfinitePlace.norm_embedding_eq]
  exact congrArg w (quadExtGalAut_sq F hσ x)

lemma quadSigmaGL2Adele_involutive {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (g : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
    quadSigmaGL2Adele F d (quadSigmaGL2Adele F d g) = g := by
  have had : ∀ x : New.𝔸f (quadExtField F d), quadSigmaAdele F d (quadSigmaAdele F d x) = x := fun x ↦ by
    rw [quadSigmaAdele, New.adeleMap_adeleMap, show (quadExtGalAut F d).toRingHom.comp
      (quadExtGalAut F d).toRingHom = RingHom.id _ from RingHom.ext (quadExtGalAut_sq F hσ),
      New.adeleMap_id]
  ext i j; simp [quadSigmaGL2Adele, Matrix.GeneralLinearGroup.map_apply, had]

/-- `quadSigmaAction F d` is an involution whenever `σ(√d) = -√d`. -/
theorem quadSigmaAction_involutive {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (f : AdelicFn (quadExtField F d)) :
    quadSigmaAction F d (quadSigmaAction F d f) = f := by
  ext z g
  change f (fun w ↦ z (quadSigmaInfPlace F d (quadSigmaInfPlace F d w)))
      (quadSigmaGL2Adele F d (quadSigmaGL2Adele F d g)) = f z g
  rw [show (fun w ↦ z (quadSigmaInfPlace F d (quadSigmaInfPlace F d w))) = z from
      funext fun w ↦ by rw [quadSigmaInfPlace_involutive F hσ w],
    quadSigmaGL2Adele_involutive F hσ g]

omit [NumberField F] in
lemma map_quadExtLevel (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    Ideal.map (RingOfIntegers.mapRingEquiv (quadExtGalAut F d).toRingEquiv).toRingHom
      (quadExtLevel F d 𝔫).1 = (quadExtLevel F d 𝔫).1 := by
  change Ideal.map _ (Ideal.map (algebraMap (𝓞 F) (𝓞 (quadExtField F d))) 𝔫.1) =
    Ideal.map (algebraMap (𝓞 F) (𝓞 (quadExtField F d))) 𝔫.1
  rw [Ideal.map_map]; congr 1; ext a
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe]
  exact congrArg Subtype.val ((quadExtGalAut F d).commutes (a : F))

omit [NumberField F] in
lemma comap_quadExtGalAut_sq {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : HeightOneSpectrum (𝓞 (quadExtField F d))) :
    New.FinPlace.comap (quadExtGalAut F d).toRingHom
      (New.FinPlace.comap (quadExtGalAut F d).toRingHom w) = w :=
  HeightOneSpectrum.ext (Ideal.ext fun x ↦ by
    let eO := RingOfIntegers.mapRingEquiv (quadExtGalAut F d).toRingEquiv
    change eO (eO x) ∈ w.asIdeal ↔ x ∈ w.asIdeal
    rw [show eO (eO x) = x from RingOfIntegers.coe_injective (quadExtGalAut_sq F hσ x.1)])

lemma comap_quadExtGalAut_dvd {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    (v : HeightOneSpectrum (𝓞 (quadExtField F d)))
    (hv : v.asIdeal ∣ (quadExtLevel F d 𝔫).1) :
    (New.FinPlace.comap (quadExtGalAut F d).toRingHom v).asIdeal ∣ (quadExtLevel F d 𝔫).1 := by
  let eO := RingOfIntegers.mapRingEquiv (quadExtGalAut F d).toRingEquiv
  rw [Ideal.dvd_iff_le] at hv ⊢
  calc (quadExtLevel F d 𝔫).1
      = (Ideal.map eO.toRingHom (quadExtLevel F d 𝔫).1).comap eO.toRingHom :=
          (Ideal.comap_map_of_bijective eO.toRingHom eO.bijective).symm
    _ = (quadExtLevel F d 𝔫).1.comap eO.toRingHom := by rw [map_quadExtLevel F d 𝔫]
    _ ≤ v.asIdeal.comap eO.toRingHom := Ideal.comap_mono hv

lemma quadSigmaGL2Adele_mem_K1 {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    {u : GL (Fin 2) (New.𝔸f (quadExtField F d))} (hu : u ∈ K1 (quadExtLevel F d 𝔫)) :
    quadSigmaGL2Adele F d u ∈ K1 (quadExtLevel F d 𝔫) := by
  let F₀ := quadExtField F d; let σ := quadExtGalAut F d
  let eO := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  rw [K1, mem_level1_iff] at hu ⊢
  obtain ⟨hg, hginv, hc, hd1⟩ := hu
  have had : ∀ x ∈ integralAdeles (𝓞 F₀) F₀,
      quadSigmaAdele F d x ∈ integralAdeles (𝓞 F₀) F₀ := fun x hx ↦ by
    rw [mem_integralAdeles] at hx ⊢; intro w
    rw [quadSigmaAdele, New.adeleMap_apply σ.toRingHom rfl,
      HeightOneSpectrum.mem_adicCompletionIntegers,
      New.v_locMap_eq_of_surjective σ.toRingHom rfl σ.surjective]
    exact hx _
  let σInt : integralAdeles (𝓞 F₀) F₀ →+* integralAdeles (𝓞 F₀) F₀ :=
    { toFun := fun x ↦ ⟨quadSigmaAdele F d x.1, had x.1 x.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  have hcomp : ∀ x : integralAdeles (𝓞 F₀) F₀,
      x ∈ completedIdeal F₀ (quadExtLevel F d 𝔫).1 →
      σInt x ∈ completedIdeal F₀ (quadExtLevel F d 𝔫).1 := fun x hx ↦ by
    rw [completedIdeal_def] at hx ⊢
    have hσ_alg : σInt.comp (algebraMap (𝓞 F₀) (integralAdeles (𝓞 F₀) F₀)) =
        (algebraMap (𝓞 F₀) (integralAdeles (𝓞 F₀) F₀)).comp eO.toRingHom :=
      RingHom.ext fun a ↦ Subtype.ext (New.adeleMap_algebraMap σ.toRingHom a.1)
    have hx' := Ideal.mem_map_of_mem σInt hx
    rwa [Ideal.map_map, hσ_alg, ← Ideal.map_map, map_quadExtLevel F d 𝔫] at hx'
  refine ⟨fun i j ↦ had _ (hg i j), fun i j ↦ ?_, hcomp _ hc, ?_⟩
  · rw [← map_inv]; exact had _ (hginv i j)
  · convert hcomp _ hd1 using 1
    ext; simp [quadSigmaGL2Adele, Matrix.GeneralLinearGroup.map_apply, σInt]

omit [NumberField F] in
lemma algebraMap_norm_eq_mul_sigma {d : ℕ}
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (x : quadExtField F d) :
    algebraMap F (quadExtField F d) (Algebra.norm F x) = x * quadExtGalAut F d x := by
  let F₀ := quadExtField F d; let σ := quadExtGalAut F d
  let pb : PowerBasis F F₀ := IntermediateField.adjoin.powerBasis (isIntegral_quadSqrt F d)
  have hdim : pb.dim = 2 := by rw [← pb.finrank, h2]
  obtain ⟨f, hf_deg, hf⟩ := pb.exists_eq_aeval x
  have hf_lt : f.natDegree < 2 := hdim ▸ hf_deg
  have hf_eq : f = Polynomial.C (f.coeff 0) + Polynomial.C (f.coeff 1) * Polynomial.X := by
    ext n; rcases n with _ | _ | n <;> [simp; simp;
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show f.natDegree < n + 2 by omega)]]
  set a := f.coeff 0; set b := f.coeff 1
  have hsq : (quadExtSqrtMem F d) ^ 2 = (d : F₀) := Subtype.ext (Rational.realQuadSqrt_sq d)
  have hx_eq : x = algebraMap F F₀ a + algebraMap F F₀ b * quadExtSqrtMem F d := by
    rw [hf, hf_eq, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X]; rfl
  have hσx : σ x = algebraMap F F₀ a - algebraMap F F₀ b * quadExtSqrtMem F d := by
    rw [hx_eq, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, hσ]; ring
  let B : Module.Basis (Fin 2) F F₀ := pb.basis.reindex (finCongr hdim)
  have hB0 : B 0 = 1 := by simp [B]
  have hB1 : B 1 = quadExtSqrtMem F d := by simp [B]; rfl
  have hnorm_mat : Algebra.norm F x = a ^ 2 - (d : F) * b ^ 2 := by
    rw [Algebra.norm_eq_matrix_det B, Matrix.det_fin_two]
    have hm0 : Algebra.lmul F F₀ x (B 0) = a • B 0 + b • B 1 := by
      rw [hB0, hB1, Algebra.smul_def, Algebra.smul_def, mul_one]; change x * 1 = _; rw [mul_one, hx_eq]
    have hm1 : Algebra.lmul F F₀ x (B 1) = ((d : F) * b) • B 0 + a • B 1 := by
      rw [hB0, hB1, Algebra.smul_def, Algebra.smul_def, mul_one]
      change x * quadExtSqrtMem F d = _; rw [hx_eq, add_mul, mul_assoc, ← sq, hsq, map_mul, map_natCast]; ring
    have hc (j : Fin 2) (v : F₀) (hv : Algebra.lmul F F₀ x (B j) = v) (i : Fin 2) :
        Algebra.leftMulMatrix B x i j = B.repr v i := by
      rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, hv]
    simp only [hc 0 _ hm0, hc 1 _ hm1, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    norm_num; ring
  rw [hnorm_mat, show quadExtGalAut F d x = σ x from rfl, hσx, hx_eq]
  simp only [map_sub, map_pow, map_mul, map_natCast]; ring_nf; rw [hsq]; ring

lemma relNorm_prime_mem {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    (w : HeightOneSpectrum (𝓞 (quadExtField F d))) (hw : ¬ w.asIdeal ∣ (quadExtLevel F d 𝔫).1) :
    Ideal.relNorm (𝓞 F) w.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) := by
  rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
  refine ⟨Ideal.relNorm_eq_bot_iff.not.mpr w.ne_bot, ?_⟩
  by_contra hne
  obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ hne
  let p := w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 (quadExtField F d)))
  have hp_prime : p.IsPrime := Ideal.IsPrime.comap _
  have : w.asIdeal.LiesOver p := ⟨rfl⟩
  have hp_bot : p ≠ ⊥ := fun h ↦
    have : w.asIdeal.LiesOver (⊥ : Ideal (𝓞 F)) := ⟨h.symm⟩
    w.ne_bot (Ideal.eq_bot_of_liesOver_bot (𝓞 F) w.asIdeal)
  obtain ⟨s, hs⟩ := Ideal.exists_relNorm_eq_pow_of_isPrime w.asIdeal p
  have hp_le : p ≤ q := by
    have hq_le : p ^ s ≤ q := hs ▸ le_trans le_sup_left hle
    clear hs; induction s with
    | zero => exfalso; exact hq.ne_top (top_le_iff.mp (by simpa using hq_le))
    | succ s ih => rw [pow_succ] at hq_le; exact (hq.isPrime.mul_le.mp hq_le).elim ih id
  exact hw (Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mpr
    (le_trans (le_trans le_sup_right hle) ((hp_prime.isMaximal hp_bot).eq_of_le hq.ne_top hp_le).symm.le)))



/-- Odd `w₁`-adic valuation of `det N_σ(γ)` kills all twisted-central and twisted-parabolic
orbits in `GL₂(F₀)`. -/
theorem not_quadTwisted_central_or_parabolic_of_odd_det {d : ℕ}
    (w₁ : HeightOneSpectrum (𝓞 (quadExtField F d)))
    (γ : GL (Fin 2) (quadExtField F d))
    (hodd : Odd (adicOrd (Units.map (algebraMap (quadExtField F d)
      (New.𝔸f (quadExtField F d))).toMonoidHom (quadTwistedNormGL2 F d γ).det) w₁)) :
    ¬ IsQuadTwistedCentral F d γ ∧ ¬ IsQuadTwistedParabolic F d γ := by
  let F₀ := quadExtField F d
  have hnot_sq (u : F₀ˣ) (hu : (quadTwistedNormGL2 F d γ).det = u ^ 2) : False := by
    have hmap : Units.map (algebraMap F₀ (New.𝔸f F₀)).toMonoidHom (quadTwistedNormGL2 F d γ).det =
        (Units.map (algebraMap F₀ (New.𝔸f F₀)).toMonoidHom u) ^ 2 := by rw [hu, map_pow]
    rw [hmap, adicOrd_pow] at hodd
    exact (Int.not_odd_iff_even.mpr (even_two_mul _)) (by simpa using hodd)
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩; refine hnot_sq c (Units.ext ?_)
    change ((quadTwistedNormGL2 F d γ : Matrix (Fin 2) (Fin 2) F₀)).det = (c : F₀) ^ 2
    rw [hc]; simp [sq]
  · rintro ⟨htr, _⟩
    set t := Matrix.trace (quadTwistedNormGL2 F d γ : Matrix (Fin 2) (Fin 2) F₀)
    have hdet : ((quadTwistedNormGL2 F d γ).det : F₀) = (t / 2) ^ 2 := by
      have h4 : (4 : F₀) ≠ 0 := by norm_num
      field_simp; linear_combination -htr
    have ht0 : t / 2 ≠ 0 := fun h0 ↦
      (quadTwistedNormGL2 F d γ).det.ne_zero (by rw [hdet, h0, zero_pow two_ne_zero])
    exact hnot_sq (Units.mk0 (t / 2) ht0) (Units.ext (by simpa using hdet))

end Lib.HilbertGalois
