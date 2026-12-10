module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeSplitMatch
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorPureTensor
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorShiftMatch
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsNorm
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceTestFnSplit
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceTestFnWordDefs
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorPlaces
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsLocConv
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Local wrappers for `QuadBaseChangeTraceFactor`

* `pureTensorGL2_localQuadRam_eq_adelicPureTensor`, `not_dvd_quadRamSet_of_hsplit`,
  `not_dvd_quadExtLevel_of_nonSplit`: pure-tensor and coprimality helpers.
* `splitLocRingEquivAt`, `splitLocGLEquivAt`, `quadNormIdele_eval_nonsplit`,
  `quadNormIdele_eval_split`: local evaluation of `quadNormIdele` at non-split and split places.
* `local_twisted_orbital_split_word`, `local_twisted_orbital_inert_word`,
  `local_twisted_orbital_ram_word`: shifted word-level local twisted orbital matching.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

section M13PureTensorAndCoprime

lemma pureTensorGL2_localQuadRam_eq_adelicPureTensor {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    {S : Finset (New.FinPlace F)} (hRS : (quadRamSet_finite F d).toFinset ⊆ S)
    (h𝔫S : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 → v ∈ S)
    (f : ∀ v : New.FinPlace F, GL (Fin 2) (New.LocField v) → ℂ) :
    pureTensorGL2 (localQuadRamSubgroup F d 𝔫) S f = adelicPureTensor S f := by
  ext g
  simp only [pureTensorGL2, adelicPureTensor]
  have hiff : (∀ v ∉ S, Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) g ∈
        localQuadRamSubgroup F d 𝔫 v) ↔
      (∀ v ∉ S, evalGL v g ∈ New.localIntGL (Fin 2) v) :=
    forall₂_congr fun v hv ↦ by
      have hnram : v ∉ quadRamSet F d :=
        fun h ↦ hv (hRS ((quadRamSet_finite F d).mem_toFinset.mpr h))
      have hndvd : ¬ v.asIdeal ∣ 𝔫.1 := fun h ↦ hv (h𝔫S v h)
      rw [localQuadRamSubgroup, ite_eq_right_iff.mpr fun h ↦ absurd h hnram,
        localK1_eq_localIntGL_of_not_dvd 𝔫 hndvd]
      rfl
  simp only [hiff]; rfl

lemma not_dvd_quadRamSet_of_hsplit {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    {𝔫 : (Ideal (𝓞 F))⁰}
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂) :
    ∀ v ∈ quadRamSet F d, ¬ v.asIdeal ∣ 𝔫.1 :=
  fun _ hv hdvd ↦ let ⟨_, _, hne, hb₁, hb₂, _⟩ := hsplit_n _ hdvd
    split_not_mem_quadRamSet F h2 hne hb₁ hb₂ hv

lemma not_dvd_quadExtLevel_of_nonSplit {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) {𝔫 : (Ideal (𝓞 F))⁰}
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w) :
    ¬ w.asIdeal ∣ (quadExtLevel F d 𝔫).1 := fun hdvd ↦ by
  have hvb : (w.below F).asIdeal ∣ 𝔫.1 :=
    Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mp (Ideal.dvd_iff_le.mp hdvd))
  obtain ⟨w₁, w₂, hne, hb₁, hb₂, hw₁₂⟩ := hsplit_n (w.below F) hvb
  exact not_split_and_nonSplit F h2 hσ hne hb₁ hb₂ hw₁₂ rfl hwσ

end M13PureTensorAndCoprime

section NormEvalHelpers

/-- Transported split local ring isomorphism `LocField v ≃+* LocField w` for `w.below F = v`. -/
def splitLocRingEquivAt {d : ℕ} {v : New.FinPlace F} {w : New.FinPlace (quadExtField F d)}
    (hb : w.below F = v) (hram : w.asIdeal.ramificationIdx (𝓞 F) = 1) (hq : w.q = v.q) :
    New.LocField v ≃+* New.LocField w :=
  hb ▸ splitLocRingEquiv F hram (hb.symm ▸ hq)

/-- Transported split local `GL₂` isomorphism `GL₂(LocField v) ≃* GL₂(LocField w)` for `w.below F = v`. -/
def splitLocGLEquivAt {d : ℕ} {v : New.FinPlace F} {w : New.FinPlace (quadExtField F d)}
    (hb : w.below F = v) (hram : w.asIdeal.ramificationIdx (𝓞 F) = 1) (hq : w.q = v.q) :
    GL (Fin 2) (New.LocField v) ≃* GL (Fin 2) (New.LocField w) :=
  hb ▸ splitLocGLEquiv F hram (hb.symm ▸ hq)

lemma splitLocRingEquivAt_apply {d : ℕ} {v : New.FinPlace F} {w : New.FinPlace (quadExtField F d)}
    (hb : w.below F = v) (hram : w.asIdeal.ramificationIdx (𝓞 F) = 1) (hq : w.q = v.q)
    (x : New.LocField v) :
    splitLocRingEquivAt F hb hram hq x = New.locMap (algebraMap F (quadExtField F d)) hb x := by
  subst hb; rfl

lemma localConvPow_localHeckeK1_splitLocGLEquivAt {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    {v : New.FinPlace F} {w : New.FinPlace (quadExtField F d)} (hb : w.below F = v)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 1) (hq : w.q = v.q)
    (n : ℕ) (M : GL (Fin 2) (New.LocField v)) :
    localConvPow w (localK1 (quadExtLevel F d 𝔫) w) (localHeckeK1 (quadExtLevel F d 𝔫) w) n
        (splitLocGLEquivAt F hb hram hq M) =
      localConvPow v (localK1 𝔫 v) (localHeckeK1 𝔫 v) n M := by
  subst hb; exact localConvPow_localHeckeK1_splitLocGLEquiv F 𝔫 hram hq n M

private lemma locMap_sigma_comap {d : ℕ} (x : New.𝔸f (quadExtField F d))
    {w w' : New.FinPlace (quadExtField F d)}
    (h : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w') :
    New.locMap (quadExtGalAut F d).toRingHom rfl
        (x (New.FinPlace.comap (quadExtGalAut F d).toRingHom w)) =
      New.locMap (quadExtGalAut F d).toRingHom h (x w') := by
  subst h; rfl

lemma quadNormIdele_eval_nonsplit {d : ℕ} (hd : d.Prime)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (z : (New.𝔸f (quadExtField F d))ˣ) :
    ((quadNormIdele F d hσ z : (New.𝔸f F)ˣ) : New.𝔸f F) (w.below F) =
      (localNormAt F hd h2 hσ w hwσ (Units.map (adeleEvalRingHom w).toMonoidHom z)).1 := by
  apply (New.locMap (algebraMap F (quadExtField F d)) (u := w.below F) (w := w) rfl).injective
  have hev := quadNormAdele_evalAt F hσ z.1 w
  have hloc := congrArg Units.val
    (locMap_localNormAt F hd h2 hσ w hwσ (Units.map (adeleEvalRingHom w).toMonoidHom z))
  change New.locMap (algebraMap F (quadExtField F d)) rfl
      (quadNormAdele F d hσ z.1 (w.below F)) = _
  rw [hev, locMap_sigma_comap F z.1 hwσ]; exact hloc.symm

lemma quadNormIdele_eval_split {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {v : New.FinPlace F} {w₁ w₂ : New.FinPlace (quadExtField F d)}
    (hb₁ : w₁.below F = v) (hb₂ : w₂.below F = v)
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (hram₁ : w₁.asIdeal.ramificationIdx (𝓞 F) = 1) (hq₁ : w₁.q = v.q)
    (hram₂ : w₂.asIdeal.ramificationIdx (𝓞 F) = 1) (hq₂ : w₂.q = v.q)
    (z : (New.𝔸f (quadExtField F d))ˣ) :
    ((quadNormIdele F d hσ z : (New.𝔸f F)ˣ) : New.𝔸f F) v =
      (splitLocRingEquivAt F hb₁ hram₁ hq₁).symm (z.1 w₁) *
        (splitLocRingEquivAt F hb₂ hram₂ hq₂).symm (z.1 w₂) := by
  subst hb₁
  apply (splitLocRingEquivAt F rfl hram₁ hq₁).injective
  rw [map_mul, (splitLocRingEquivAt F rfl hram₁ hq₁).apply_symm_apply]
  have h1 : splitLocRingEquivAt F rfl hram₁ hq₁
      (((quadNormIdele F d hσ z : (New.𝔸f F)ˣ) : New.𝔸f F) (w₁.below F)) =
      z.1 w₁ * New.locMap (quadExtGalAut F d).toRingHom rfl
        (z.1 (New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁)) := by
    rw [splitLocRingEquivAt_apply]; exact quadNormAdele_evalAt F hσ z.1 w₁
  let y₂ := (splitLocRingEquivAt F hb₂ hram₂ hq₂).symm (z.1 w₂)
  have hy₂ : New.locMap (algebraMap F (quadExtField F d)) hb₂ y₂ = z.1 w₂ := by
    rw [← splitLocRingEquivAt_apply F hb₂ hram₂ hq₂ y₂]
    exact (splitLocRingEquivAt F hb₂ hram₂ hq₂).apply_symm_apply (z.1 w₂)
  have h2 : New.locMap (quadExtGalAut F d).toRingHom hwσ (z.1 w₂) =
      splitLocRingEquivAt F rfl hram₁ hq₁ y₂ := by
    rw [← hy₂, locSigma_comp_splitLocMap F hb₂.symm hwσ y₂, splitLocRingEquivAt_apply]
  rw [h1, locMap_sigma_comap F z.1 hwσ, h2]

end NormEvalHelpers

section SplitAndNonSplitWordWrappers

private def leftMulQuotEquiv {G : Type*} [Group G] (U : Subgroup G) (s : G) :
    (G ⧸ U) ≃ (G ⧸ U) where
  toFun := Quotient.lift (fun x ↦ QuotientGroup.mk (s * x)) fun _ _ h ↦
    QuotientGroup.eq.mpr (by simpa [mul_assoc] using QuotientGroup.leftRel_apply.mp h)
  invFun := Quotient.lift (fun x ↦ QuotientGroup.mk (s⁻¹ * x)) fun _ _ h ↦
    QuotientGroup.eq.mpr (by simpa [mul_assoc] using QuotientGroup.leftRel_apply.mp h)
  left_inv := Quotient.ind fun x ↦ by change QuotientGroup.mk (s⁻¹ * (s * x)) = _; simp
  right_inv := Quotient.ind fun x ↦ by change QuotientGroup.mk (s * (s⁻¹ * x)) = _; simp

private lemma leftMulQuotEquiv_out {G : Type*} [Group G] (U : Subgroup G) (s : G) (q : G ⧸ U) :
    ∃ k : U, (leftMulQuotEquiv U s q).out = s * q.out * k.1 := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U (s * q.out)
  refine ⟨k, ?_⟩
  have hmk : leftMulQuotEquiv U s q = QuotientGroup.mk (s * q.out) := by
    nth_rw 1 [← QuotientGroup.out_eq' q]; rfl
  simpa [hmk] using hk

private lemma isLocalTestFn_shift_central {K : Type} [Field K] [NumberField K]
    {v : New.FinPlace K} {U : Subgroup (GL (Fin 2) (New.LocField v))}
    {φ : GL (Fin 2) (New.LocField v) → ℂ} (hφ : IsLocalTestFn U φ) (c : (New.LocField v)ˣ) :
    IsLocalTestFn U (fun g ↦ φ (Matrix.GeneralLinearGroup.scalar (Fin 2) c * g)) := by
  let s := Matrix.GeneralLinearGroup.scalar (Fin 2) c
  refine ⟨fun u hu g ↦ by dsimp only; rw [← mul_assoc, ← scalar_comm_gl2_factor c u, mul_assoc, hφ.1 u hu],
    fun u hu g ↦ by dsimp only; rw [← mul_assoc, hφ.2.1 u hu], ?_⟩
  refine (hφ.2.2.preimage (leftMulQuotEquiv U s).injective.injOn).subset fun q hq ↦ ?_
  obtain ⟨k, hk⟩ := leftMulQuotEquiv_out U s q
  change φ (leftMulQuotEquiv U s q).out ≠ 0; rwa [hk, hφ.2.1 k.1 k.2]

private lemma localConv_shift_central {K : Type} [Field K] [NumberField K]
    {v : New.FinPlace K} {U : Subgroup (GL (Fin 2) (New.LocField v))}
    {φ₁ φ₂ : GL (Fin 2) (New.LocField v) → ℂ}
    (hφ₁ : IsLocalTestFn U φ₁) (hφ₂ : IsLocalTestFn U φ₂)
    (c₁ c₂ : (New.LocField v)ˣ) (g : GL (Fin 2) (New.LocField v)) :
    localConv v U
        (fun x ↦ φ₁ (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁ * x))
        (fun x ↦ φ₂ (Matrix.GeneralLinearGroup.scalar (Fin 2) c₂ * x)) g =
      localConv v U φ₁ φ₂ (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂) * g) := by
  let s₁ := Matrix.GeneralLinearGroup.scalar (Fin 2) c₁
  let s₂ := Matrix.GeneralLinearGroup.scalar (Fin 2) c₂
  have hs12 : s₁ * s₂ = Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂) := by
    apply Units.ext; ext i j; simp [s₁, s₂, Matrix.GeneralLinearGroup.coe_scalar]
  let e := leftMulQuotEquiv U s₁
  simp only [localConv]; symm; rw [← e.tsum_eq]
  refine tsum_congr fun q ↦ ?_
  obtain ⟨k, hk⟩ := leftMulQuotEquiv_out U s₁ q
  have h2 : (e q).out⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂) * g) =
      k.1⁻¹ * (s₂ * (q.out⁻¹ * g)) := by
    rw [hk, ← hs12, mul_inv_rev, mul_inv_rev, ← mul_assoc s₂, ← scalar_comm_gl2_factor c₂ q.out⁻¹]
    dsimp only [s₂]; group
  rw [h2, hk, hφ₁.2.1 k.1 k.2, hφ₂.1 k.1⁻¹ (U.inv_mem k.2)]

lemma splitStab_mul {G : Type*} [Group G] {γ₁ γ₂ : G} {a b : G × G}
    (ha : a.1 * γ₁ * a.2⁻¹ = γ₁ ∧ a.2 * γ₂ * a.1⁻¹ = γ₂)
    (hb : b.1 * γ₁ * b.2⁻¹ = γ₁ ∧ b.2 * γ₂ * b.1⁻¹ = γ₂) :
    (a * b).1 * γ₁ * (a * b).2⁻¹ = γ₁ ∧ (a * b).2 * γ₂ * (a * b).1⁻¹ = γ₂ :=
  ⟨by calc a.1 * b.1 * γ₁ * (a.2 * b.2)⁻¹ = a.1 * (b.1 * γ₁ * b.2⁻¹) * a.2⁻¹ := by group
        _ = γ₁ := by rw [hb.1, ha.1],
   by calc a.2 * b.2 * γ₂ * (a.1 * b.1)⁻¹ = a.2 * (b.2 * γ₂ * b.1⁻¹) * a.1⁻¹ := by group
        _ = γ₂ := by rw [hb.2, ha.2]⟩

lemma splitStab_inv {G : Type*} [Group G] {γ₁ γ₂ : G} {a : G × G}
    (ha : a.1 * γ₁ * a.2⁻¹ = γ₁ ∧ a.2 * γ₂ * a.1⁻¹ = γ₂) :
    a⁻¹.1 * γ₁ * a⁻¹.2⁻¹ = γ₁ ∧ a⁻¹.2 * γ₂ * a⁻¹.1⁻¹ = γ₂ :=
  ⟨by calc a.1⁻¹ * γ₁ * (a.2⁻¹)⁻¹ = a.1⁻¹ * (a.1 * γ₁ * a.2⁻¹) * a.2 := by rw [inv_inv, ha.1]
        _ = γ₁ := by group,
   by calc a.2⁻¹ * γ₂ * (a.1⁻¹)⁻¹ = a.2⁻¹ * (a.2 * γ₂ * a.1⁻¹) * a.1 := by rw [inv_inv, ha.2]
        _ = γ₂ := by group⟩

lemma nonSplitStab_mul {G : Type*} [Group G] {σ : G →* G} {γ a b : G}
    (ha : a * γ * (σ a)⁻¹ = γ) (hb : b * γ * (σ b)⁻¹ = γ) : (a * b) * γ * (σ (a * b))⁻¹ = γ := by
  rw [map_mul, mul_inv_rev]; calc a * b * γ * ((σ b)⁻¹ * (σ a)⁻¹) = a * (b * γ * (σ b)⁻¹) * (σ a)⁻¹ := by group
    _ = γ := by rw [hb, ha]

lemma nonSplitStab_inv {G : Type*} [Group G] {σ : G →* G} {γ a : G}
    (ha : a * γ * (σ a)⁻¹ = γ) : a⁻¹ * γ * (σ a⁻¹)⁻¹ = γ := by
  rw [map_inv, inv_inv]; calc a⁻¹ * γ * σ a = a⁻¹ * (a * γ * (σ a)⁻¹) * σ a := by rw [ha]
    _ = γ := by group

/-- M7: Shifted word-level split orbital matching at a split place `v = w₁ w₂`. -/
theorem local_twisted_orbital_split_word {d ℓ : ℕ}
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) (𝔫 : (Ideal (𝓞 F))⁰)
    {g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid}} {L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}}
    {n : New.FinPlace (quadExtField F d) → ℕ} (hn : n ∈ qbcWordUpExps F g₀.1 L)
    {v : New.FinPlace F} {w₁ w₂ : New.FinPlace (quadExtField F d)}
    (hne : w₁ ≠ w₂) (hb₁ : w₁.below F = v) (hb₂ : w₂.below F = v)
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (hram₁ : w₁.asIdeal.ramificationIdx (𝓞 F) = 1) (hq₁ : w₁.q = v.q)
    (hram₂ : w₂.asIdeal.ramificationIdx (𝓞 F) = 1) (hq₂ : w₂.q = v.q)
    (z₁ z₂ : (New.LocField v)ˣ) (γ₁ γ₂ : GL (Fin 2) (New.LocField v))
    (hreg : ((γ₁ * γ₂ : GL (Fin 2) (New.LocField v)) : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace ^ 2 ≠
      4 * ((γ₁ * γ₂).det : New.LocField v)) :
    let Z_split : Subgroup (GL (Fin 2) (New.LocField v) × GL (Fin 2) (New.LocField v)) :=
      { carrier := {p | p.1 * γ₁ * p.2⁻¹ = γ₁ ∧ p.2 * γ₂ * p.1⁻¹ = γ₂}
        one_mem' := by simp, mul_mem' := splitStab_mul, inv_mem' := splitStab_inv }
    let Z_prod : Subgroup (GL (Fin 2) (New.LocField v)) := Subgroup.centralizer {γ₁ * γ₂}
    ∑' q : DoubleCoset.Quotient (Z_split : Set _) ((localK1 𝔫 v).prod (localK1 𝔫 v) : Set _),
      commensIndex (maxCompactSubgroup Z_split)
        (Z_split ⊓ ((localK1 𝔫 v).prod (localK1 𝔫 v)).map (MulAut.conj q.out).toMonoidHom) *
      (qbcUpLocFactor F d 𝔫 n w₁ (splitLocGLEquivAt F hb₁ hram₁ hq₁
          (Matrix.GeneralLinearGroup.scalar (Fin 2) z₁⁻¹ * (q.out.1⁻¹ * γ₁ * q.out.2))) *
        qbcUpLocFactor F d 𝔫 n w₂ (splitLocGLEquivAt F hb₂ hram₂ hq₂
          (Matrix.GeneralLinearGroup.scalar (Fin 2) z₂⁻¹ * (q.out.2⁻¹ * γ₂ * q.out.1)))) =
    ∑' q : DoubleCoset.Quotient (Z_prod : Set _) (localK1 𝔫 v : Set _),
      commensIndex (maxCompactSubgroup Z_prod)
        (Z_prod ⊓ (localK1 𝔫 v).map (MulAut.conj q.out).toMonoidHom) *
      qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L) v
        (Matrix.GeneralLinearGroup.scalar (Fin 2) (z₁ * z₂)⁻¹ * (q.out⁻¹ * (γ₁ * γ₂) * q.out)) := by
  intro Z_split Z_prod
  let φ (m : ℕ) (z : (New.LocField v)ˣ) (g : GL (Fin 2) (New.LocField v)) : ℂ :=
    localConvPow v (localK1 𝔫 v) (localHeckeK1 𝔫 v) m (Matrix.GeneralLinearGroup.scalar (Fin 2) z⁻¹ * g)
  have hT := isLocalTestFn_localHeckeK1 𝔫 v
  have hψ₁ := isLocalTestFn_localConvPow hT (n w₁)
  have hψ₂ := isLocalTestFn_localConvPow hT (n w₂)
  have hsplit := local_twisted_orbital_split F v (localK1 𝔫 v)
    (isOpen_localK1_factor 𝔫 v) (isCompact_localK1_factor 𝔫 v) (φ (n w₁) z₁) (φ (n w₂) z₂)
    (isLocalTestFn_shift_central hψ₁ z₁⁻¹) (isLocalTestFn_shift_central hψ₂ z₂⁻¹) γ₁ γ₂ hreg
  have hlhs : ∀ g₁ g₂, qbcUpLocFactor F d 𝔫 n w₁ (splitLocGLEquivAt F hb₁ hram₁ hq₁
        (Matrix.GeneralLinearGroup.scalar (Fin 2) z₁⁻¹ * g₁)) *
      qbcUpLocFactor F d 𝔫 n w₂ (splitLocGLEquivAt F hb₂ hram₂ hq₂
        (Matrix.GeneralLinearGroup.scalar (Fin 2) z₂⁻¹ * g₂)) = φ (n w₁) z₁ g₁ * φ (n w₂) z₂ g₂ := fun g₁ g₂ ↦ by
    simp only [qbcUpLocFactor, localConvPow_localHeckeK1_splitLocGLEquivAt F 𝔫 hb₁ hram₁ hq₁,
      localConvPow_localHeckeK1_splitLocGLEquivAt F 𝔫 hb₂ hram₂ hq₂, φ]
  have hnram : v ∉ quadRamSet F d := split_not_mem_quadRamSet F h2 hne hb₁ hb₂
  have hni : ¬ ∃ w : New.FinPlace (quadExtField F d), w.below F = v ∧ w.q = v.q ^ 2 :=
    fun ⟨w, hwb, hqw⟩ ↦ not_inert_of_split F h2 hne hb₁ hb₂ hwb hqw
  have hconv : ∀ g, (∑' r : GL (Fin 2) (New.LocField v) ⧸ localK1 𝔫 v,
        φ (n w₁) z₁ r.out * φ (n w₂) z₂ (r.out⁻¹ * g)) =
      qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L) v
        (Matrix.GeneralLinearGroup.scalar (Fin 2) (z₁ * z₂)⁻¹ * g) := fun g ↦ by
    change localConv v (localK1 𝔫 v) (φ (n w₁) z₁) (φ (n w₂) z₂) g = _
    rw [localConv_shift_central hψ₁ hψ₂ z₁⁻¹ z₂⁻¹, ← mul_inv, localConvPow_add hT (n w₁) (n w₂),
      mem_qbcWordUpExps_split_sum F h2 hσ hn hne hb₁ hb₂ hwσ]
    simp only [qbcDownLocFactor, hnram, ↓reduceDIte, hni, ↓reduceIte]
  simp_rw [hlhs]; rw [hsplit]; dsimp only [Z_prod]; simp_rw [hconv]

private lemma qbcUpLocFactor_nonSplit_eq {d ℓ : ℕ}
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) (𝔫 : (Ideal (𝓞 F))⁰)
    {g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid}} {L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}}
    {n : New.FinPlace (quadExtField F d) → ℕ} (hn : n ∈ qbcWordUpExps F g₀.1 L)
    {w : New.FinPlace (quadExtField F d)} (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hw_ndvd : ¬ w.asIdeal ∣ (quadExtLevel F d 𝔫).1) (g : GL (Fin 2) (New.LocField w)) :
    qbcUpLocFactor F d 𝔫 n w g = localConvPow w (New.localIntGL (Fin 2) w)
      (localSphericalHeckeT w) (qbcDownExp F g₀.1 L (w.below F)) g := by
  simp only [qbcUpLocFactor, mem_qbcWordUpExps_nonSplit_eq F h2 hσ hn hwσ,
    localK1_eq_localIntGL_of_not_dvd (quadExtLevel F d 𝔫) hw_ndvd,
    localHeckeK1_eq_localSphericalHeckeT (quadExtLevel F d 𝔫) hw_ndvd]

/-- M8 (inert): Shifted word-level inert orbital matching at a non-split inert place `w`. -/
theorem local_twisted_orbital_inert_word {d ℓ : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) (𝔫 : (Ideal (𝓞 F))⁰)
    {g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid}} {L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}}
    {n : New.FinPlace (quadExtField F d) → ℕ} (hn : n ∈ qbcWordUpExps F g₀.1 L)
    (w : New.FinPlace (quadExtField F d)) (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hw_ndvd : ¬ w.asIdeal ∣ (quadExtLevel F d 𝔫).1) (hinert : w.q = (w.below F).q ^ 2)
    (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    (z_w : (New.LocField w)ˣ) :
    let v := w.below F; let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let K_w := New.localIntGL (Fin 2) w; let K_v := New.localIntGL (Fin 2) v
    let s_w := Matrix.GeneralLinearGroup.scalar (Fin 2) z_w⁻¹
    let s_v := Matrix.GeneralLinearGroup.scalar (Fin 2) (localNormAt F hd h2 hσ w hwσ z_w)⁻¹
    let Z_γ : Subgroup (GL (Fin 2) (New.LocField w)) :=
      { carrier := {g | g * γ * (σ_loc g)⁻¹ = γ}
        one_mem' := by simp, mul_mem' := nonSplitStab_mul, inv_mem' := nonSplitStab_inv }
    let Z_δ : Subgroup (GL (Fin 2) (New.LocField v)) := Subgroup.centralizer {δ}
    ∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      qbcUpLocFactor F d 𝔫 n w (s_w * (q.out⁻¹ * γ * σ_loc q.out)) =
    ∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L) v (s_v * (q.out⁻¹ * δ * q.out)) := by
  intro v σ_loc K_w K_v s_w s_v Z_γ Z_δ
  have hmatch := (local_twisted_orbital_inert_and_ramified_shift F d hd hd8 h2 hσ w hwσ γ δ
    hreg hnorm (qbcDownExp F g₀.1 L v) z_w).1 hinert
  have hnram : v ∉ quadRamSet F d := by
    rcases ram_or_inert_of_nonSplit F h2 hσ hwσ with ⟨hq, _, _⟩ | ⟨_, _, _, hnram⟩
    · have hne1 : v.q ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr v.isMaximal.ne_top
      have hne0 : v.q ≠ 0 := mt (fun h ↦ Ideal.absNorm_eq_zero_iff.mp h) v.ne_bot
      have hge2 : 2 ≤ v.q := by omega
      have hq2 : v.q = v.q ^ 2 := hq.symm.trans hinert; exfalso; nlinarith
    · exact hnram
  have hdown : ∀ g, qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L) v g =
      localConvPow v K_v (localInertBaseFn v) (qbcDownExp F g₀.1 L v) g := fun g ↦ by
    have hex : ∃ u : New.FinPlace (quadExtField F d), u.below F = v ∧ u.q = v.q ^ 2 := ⟨w, rfl, hinert⟩
    simp only [qbcDownLocFactor, hnram, ↓reduceDIte, hex, ↓reduceIte]; rfl
  simp_rw [qbcUpLocFactor_nonSplit_eq F h2 hσ 𝔫 hn hwσ hw_ndvd, hdown]; exact hmatch

/-- M8 (ramified): Shifted word-level ramified orbital matching at a non-split ramified place `w`. -/
theorem local_twisted_orbital_ram_word {d ℓ : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) (𝔫 : (Ideal (𝓞 F))⁰)
    {g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid}} {L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}}
    {n : New.FinPlace (quadExtField F d) → ℕ} (hn : n ∈ qbcWordUpExps F g₀.1 L)
    (w : New.FinPlace (quadExtField F d)) (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hw_ndvd : ¬ w.asIdeal ∣ (quadExtLevel F d 𝔫).1) (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    (z_w : (New.LocField w)ˣ) :
    let v := w.below F; let hv : v ∈ quadRamSet F d := ⟨w, rfl, hram⟩
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let K_w := New.localIntGL (Fin 2) w; let K_v := New.localIntGL (Fin 2) v
    let s_w := Matrix.GeneralLinearGroup.scalar (Fin 2) z_w⁻¹
    let s_v := Matrix.GeneralLinearGroup.scalar (Fin 2) (localNormAt F hd h2 hσ w hwσ z_w)⁻¹
    let Z_γ : Subgroup (GL (Fin 2) (New.LocField w)) :=
      { carrier := {g | g * γ * (σ_loc g)⁻¹ = γ}
        one_mem' := by simp, mul_mem' := nonSplitStab_mul, inv_mem' := nonSplitStab_inv }
    let Z_δ : Subgroup (GL (Fin 2) (New.LocField v)) := Subgroup.centralizer {δ}
    ∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      qbcUpLocFactor F d 𝔫 n w (s_w * (q.out⁻¹ * γ * σ_loc q.out)) =
    ∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      localKAvg v (localRamBaseSubgroup v)
        (fun g ↦ localRamHeckeTPowAt F h2 hv (qbcDownExp F g₀.1 L v) (s_v * g))
        (q.out⁻¹ * δ * q.out) := by
  intro v hv σ_loc K_w K_v s_w s_v Z_γ Z_δ
  have hmatch := (local_twisted_orbital_inert_and_ramified_shift F d hd hd8 h2 hσ w hwσ γ δ
    hreg hnorm (qbcDownExp F g₀.1 L v) z_w).2 hram
  simp_rw [qbcUpLocFactor_nonSplit_eq F h2 hσ 𝔫 hn hwσ hw_ndvd]
  rw [← localRamHeckeTPowAt_eq F h2 hwσ hram (qbcDownExp F g₀.1 L v)] at hmatch; exact hmatch

end SplitAndNonSplitWordWrappers

end Lib.HilbertGalois
