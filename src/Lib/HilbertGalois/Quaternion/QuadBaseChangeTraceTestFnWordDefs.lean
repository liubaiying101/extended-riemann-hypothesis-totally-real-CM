module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOps
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsDown
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceTestFnSplit
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsIdeal
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsLocConv
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsRamLocBase
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Shared word definitions, local factor smoothness, and exponent matching

* `qbcWordAddCount`, `qbcWordScalar`, `qbcDownExp`, `qbcDownPlaces`, `qbcDownLocFactor`.
* `qbcWordUpExps`, `qbcUpPlaces`, `qbcUpLocFactor`.
* `mem_qbcWordUpExps_split_sum`, `mem_qbcWordUpExps_nonSplit_eq`, `mem_qbcWordUpExps_splitUMul_pos`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

section WordDefinitions

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

def qbcGenAddCount {d ℓ : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} : QBCGen F d ℓ 𝔫 → ℕ
  | .splitTAdd _ _ _ _ | .splitUAdd _ _ _ _ => 1
  | _ => 0

def qbcWordAddCount {d ℓ : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (g₀ : QBCGen F d ℓ 𝔫) (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}) : ℕ :=
  qbcGenAddCount F g₀ + (L.map fun g ↦ qbcGenAddCount F g.1).sum

def qbcGenScalar {d ℓ : ℕ} (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : QBCGen F d ℓ 𝔫 → ℂ
  | .splitTAdd v _ _ _ | .splitUAdd v _ _ _ => heckeNormFactor (k : ℤ) (primeIdeal0 v)
  | .splitTMul v _ _ _ | .splitUMul v _ _ _ =>
      heckeNormFactor (k : ℤ) (primeIdeal0 v) * heckeNormFactor (k : ℤ) (primeIdeal0 v)
  | .nonSplitT w _ =>
      if New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w then
        if w.q = (w.below F).q then heckeNormFactor (k : ℤ) (primeIdeal0 (w.below F))
        else ((w.below F).q : ℂ) ^ (k - 2)
      else 0

def qbcWordScalar {d ℓ : ℕ} (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (g₀ : QBCGen F d ℓ 𝔫) (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}) : ℂ :=
  qbcGenScalar F k 𝔫 g₀ * (L.map fun g ↦ qbcGenScalar F k 𝔫 g.1).prod

def qbcGenExpDown {d ℓ : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} : QBCGen F d ℓ 𝔫 → New.FinPlace F → ℕ
  | .splitTAdd v _ _ _ | .splitUAdd v _ _ _ => fun u ↦ if u = v then 1 else 0
  | .splitTMul v _ _ _ | .splitUMul v _ _ _ => fun u ↦ if u = v then 2 else 0
  | .nonSplitT w _ => fun u ↦ if u = w.below F then 1 else 0

def qbcDownExp {d ℓ : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (g₀ : QBCGen F d ℓ 𝔫) (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}) : New.FinPlace F → ℕ :=
  fun u ↦ qbcGenExpDown F g₀ u + (L.map fun g ↦ qbcGenExpDown F g.1 u).sum

def qbcDownPlaces (d : ℕ) {ℓ : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (g₀ : QBCGen F d ℓ 𝔫) (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}) : Finset (New.FinPlace F) :=
  (quadRamSet_finite F d).toFinset ∪
    insert (qbcGenBasePlace F g₀) (L.map fun g ↦ qbcGenBasePlace F g.1).toFinset

def qbcDownLocFactor {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (𝔫 : (Ideal (𝓞 F))⁰) (m : New.FinPlace F → ℕ) (v : New.FinPlace F) :
    GL (Fin 2) (New.LocField v) → ℂ :=
  if hv : v ∈ quadRamSet F d then ramNormCoeff v • localRamHeckeTPowAt F h2 hv (m v)
  else if ∃ w : New.FinPlace (quadExtField F d), w.below F = v ∧ w.q = v.q ^ 2 then
    localConvPow v (New.localIntGL (Fin 2) v) (localInertBaseFn v) (m v)
  else localConvPow v (localK1 𝔫 v) (localHeckeK1 𝔫 v) (m v)

def qbcGenUpExps {d ℓ : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} :
    QBCGen F d ℓ 𝔫 → List (New.FinPlace (quadExtField F d) → ℕ)
  | .splitTAdd _ _ w₁ w₂ | .splitUAdd _ _ w₁ w₂ =>
      [fun w ↦ if w = w₁ then 1 else 0, fun w ↦ if w = w₂ then 1 else 0]
  | .splitTMul _ _ w₁ w₂ | .splitUMul _ _ w₁ w₂ =>
      [fun w ↦ (if w = w₁ then 1 else 0) + (if w = w₂ then 1 else 0)]
  | .nonSplitT w _ => [fun u ↦ if u = w then 1 else 0]

def addExpLists {α : Type*} (xs ys : List (α → ℕ)) : List (α → ℕ) :=
  xs.flatMap fun x ↦ ys.map fun y a ↦ x a + y a

def qbcListUpExps {d ℓ : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} :
    List {g : QBCGen F d ℓ 𝔫 // g.IsValid} → List (New.FinPlace (quadExtField F d) → ℕ)
  | [] => [fun _ ↦ 0]
  | g :: rest => addExpLists (qbcGenUpExps F g.1) (qbcListUpExps rest)

def qbcWordUpExps {d ℓ : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (g₀ : QBCGen F d ℓ 𝔫) (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}) :
    List (New.FinPlace (quadExtField F d) → ℕ) :=
  addExpLists (qbcGenUpExps F g₀) (qbcListUpExps F L)

def qbcGenUpPlaces {d ℓ : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} :
    QBCGen F d ℓ 𝔫 → Finset (New.FinPlace (quadExtField F d))
  | .splitTAdd _ _ w₁ w₂ | .splitTMul _ _ w₁ w₂
  | .splitUAdd _ _ w₁ w₂ | .splitUMul _ _ w₁ w₂ => {w₁, w₂}
  | .nonSplitT w _ => {w}

def qbcUpPlaces {d ℓ : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (g₀ : QBCGen F d ℓ 𝔫) (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}) :
    Finset (New.FinPlace (quadExtField F d)) :=
  qbcGenUpPlaces F g₀ ∪ (L.map fun g ↦ qbcGenUpPlaces F g.1).foldr (· ∪ ·) ∅

def qbcUpLocFactor (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (n : New.FinPlace (quadExtField F d) → ℕ) (w : New.FinPlace (quadExtField F d)) :
    GL (Fin 2) (New.LocField w) → ℂ :=
  localConvPow w (localK1 (quadExtLevel F d 𝔫) w) (localHeckeK1 (quadExtLevel F d 𝔫) w) (n w)

end WordDefinitions

section WordLocalAndExps

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

lemma not_inert_of_split {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    {v : New.FinPlace F} {w₁ w₂ w : New.FinPlace (quadExtField F d)}
    (hne : w₁ ≠ w₂) (hb₁ : w₁.below F = v) (hb₂ : w₂.below F = v)
    (hwb : w.below F = v) (hq : w.q = v.q ^ 2) : False := by
  have : IsGalois F (quadExtField F d) := isGalois_quadExtField F d
  have hmul := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F) w
  rw [hwb, h2] at hmul
  have hfin := finite_places_above F h2 v
  have hge2 : 2 ≤ {u : New.FinPlace (quadExtField F d) | u.below F = v}.ncard :=
    Set.ncard_pair hne ▸ Set.ncard_le_ncard (by rintro u (rfl | rfl) <;> assumption) hfin
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hwb.symm ▸ rfl⟩
  have hp := Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal
  have hq2 : v.q ^ 2 = v.q ^ w.asIdeal.inertiaDeg (𝓞 F) := hq.symm.trans hp.symm
  have hv1 : 1 < v.q := by
    have hne1 : Ideal.absNorm v.asIdeal ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr v.isMaximal.ne_top
    have hne0 : Ideal.absNorm v.asIdeal ≠ 0 := mt (fun h ↦ Ideal.absNorm_eq_zero_iff.mp h) v.ne_bot
    change 1 < Ideal.absNorm v.asIdeal; omega
  have hf_pos : 0 < w.asIdeal.inertiaDeg (𝓞 F) := Ideal.inertiaDeg_pos w.asIdeal (𝓞 F)
  have hf2 : w.asIdeal.inertiaDeg (𝓞 F) = 2 := by
    by_contra! hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hf1 : w.asIdeal.inertiaDeg (𝓞 F) = 1 := by omega
      rw [hf1, pow_one] at hq2; nlinarith
    · have hlt2 : v.q ^ 2 < v.q ^ 3 := by nlinarith
      have hle3 : v.q ^ 3 ≤ v.q ^ w.asIdeal.inertiaDeg (𝓞 F) := Nat.pow_le_pow_right (by omega) hgt
      omega
  have he_pos : 0 < w.asIdeal.ramificationIdx (𝓞 F) := by
    by_contra! h0; have : w.asIdeal.ramificationIdx (𝓞 F) = 0 := by omega
    rw [this, zero_mul, mul_zero] at hmul; omega
  rw [hf2] at hmul; nlinarith

lemma not_dvd_of_inert {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    {𝔫 : (Ideal (𝓞 F))⁰}
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    {v : New.FinPlace F} {w : New.FinPlace (quadExtField F d)}
    (hb : w.below F = v) (hq : w.q = v.q ^ 2) : ¬ v.asIdeal ∣ 𝔫.1 := fun hv_dvd ↦ by
  obtain ⟨w₁, w₂, hne, hb₁, hb₂, _⟩ := hsplit_n v hv_dvd
  exact not_inert_of_split F h2 hne hb₁ hb₂ hb hq

lemma isLocalTestFn_qbcDownLocFactor {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (m : New.FinPlace F → ℕ) (v : New.FinPlace F) :
    IsLocalTestFn (localQuadRamSubgroup F d 𝔫 v) (qbcDownLocFactor F h2 𝔫 m v) := by
  dsimp only [qbcDownLocFactor]
  split_ifs with hv hinert
  · obtain ⟨w, rfl, hram, hwσ, -⟩ := ramPlaceAbove F h2 hv
    have hloc : localQuadRamSubgroup F d 𝔫 (w.below F) = localRamBaseSubgroup (w.below F) := by
      simp [localQuadRamSubgroup, hv]
    rw [hloc, localRamHeckeTPowAt_eq F h2 hwσ hram (m (w.below F))]
    exact isLocalTestFn_smul _ (isLocalTestFn_localRamHeckeTPow hd hd8 hσ w hwσ hram _)
  · obtain ⟨w, hwb, hq⟩ := hinert
    have hloc : localQuadRamSubgroup F d 𝔫 v = New.localIntGL (Fin 2) v := by
      simp [localQuadRamSubgroup, hv,
        localK1_eq_localIntGL_of_not_dvd 𝔫 (not_dvd_of_inert F h2 hsplit_n hwb hq)]
    rw [hloc]; exact isLocalTestFn_localConvPow (isLocalTestFn_localInertBaseFn v) _
  · have hloc : localQuadRamSubgroup F d 𝔫 v = localK1 𝔫 v := by simp [localQuadRamSubgroup, hv]
    rw [hloc]; exact isLocalTestFn_localConvPow (isLocalTestFn_localHeckeK1 𝔫 v) _

lemma isLocalTestFn_qbcUpLocFactor (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (n : New.FinPlace (quadExtField F d) → ℕ) (w : New.FinPlace (quadExtField F d)) :
    IsLocalTestFn (localK1 (quadExtLevel F d 𝔫) w) (qbcUpLocFactor F d 𝔫 n w) :=
  isLocalTestFn_localConvPow (isLocalTestFn_localHeckeK1 (quadExtLevel F d 𝔫) w) (n w)

lemma pureTensorGL2_qbcUpLocFactor_mono {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    {S₁ S₂ : Finset (New.FinPlace (quadExtField F d))} (hS : S₁ ⊆ S₂)
    {n : New.FinPlace (quadExtField F d) → ℕ} (hn : ∀ w ∈ S₂, w ∉ S₁ → n w = 0) :
    pureTensorGL2 (localK1 (quadExtLevel F d 𝔫)) S₂ (qbcUpLocFactor F d 𝔫 n) =
      pureTensorGL2 (localK1 (quadExtLevel F d 𝔫)) S₁ (qbcUpLocFactor F d 𝔫 n) :=
  pureTensorGL2_mono (localK1 (quadExtLevel F d 𝔫)) hS (qbcUpLocFactor F d 𝔫 n)
    fun w hw₂ hw₁ x ↦ by simp [qbcUpLocFactor, hn w hw₂ hw₁, localConvPow]

private lemma length_addExpLists {α : Type*} (xs ys : List (α → ℕ)) :
    (addExpLists xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [addExpLists]
  | cons x rest ih =>
    simp only [addExpLists, List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
    have : (addExpLists rest ys).length = rest.length * ys.length := ih
    dsimp only [addExpLists] at this
    rw [this]; ring

lemma qbcWordUpExps_length {d ℓ : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (g₀ : QBCGen F d ℓ 𝔫) (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}) :
    (qbcWordUpExps F g₀ L).length = 2 ^ qbcWordAddCount F g₀ L := by
  have hgen (g : QBCGen F d ℓ 𝔫) : (qbcGenUpExps F g).length = 2 ^ qbcGenAddCount F g := by
    cases g <;> simp [qbcGenUpExps, qbcGenAddCount]
  have hL : (qbcListUpExps F L).length = 2 ^ (L.map fun g ↦ qbcGenAddCount F g.1).sum := by
    induction L with
    | nil => simp [qbcListUpExps]
    | cons a rest ih =>
      simp only [qbcListUpExps, length_addExpLists, hgen a.1, ih, List.map_cons, List.sum_cons,
        pow_add]
  simp only [qbcWordUpExps, length_addExpLists, hgen g₀, hL, qbcWordAddCount, pow_add]

private lemma split_pair_eq_of_valid {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {v : New.FinPlace F} {w₁ w₂ a₁ a₂ : New.FinPlace (quadExtField F d)}
    (hne : w₁ ≠ w₂) (hb₁ : w₁.below F = v) (hb₂ : w₂.below F = v)
    (hσ₁ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (ha₁ : a₁.below F = v) (_ha₂ : a₂.below F = v)
    (hσa : New.FinPlace.comap (quadExtGalAut F d).toRingHom a₁ = a₂) :
    (a₁ = w₁ ∧ a₂ = w₂) ∨ (a₁ = w₂ ∧ a₂ = w₁) := by
  have : IsGalois F (quadExtField F d) := isGalois_quadExtField F d
  have hmul := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F) w₁
  rw [hb₁, h2] at hmul
  have hfin := finite_places_above F h2 v
  have hsub : ({w₁, w₂} : Set (New.FinPlace (quadExtField F d))) ⊆ {u | u.below F = v} := by
    rintro u (rfl | rfl) <;> assumption
  have hge2 : 2 ≤ {u : New.FinPlace (quadExtField F d) | u.below F = v}.ncard :=
    Set.ncard_pair hne ▸ Set.ncard_le_ncard hsub hfin
  have hef_pos : 0 < w₁.asIdeal.ramificationIdx (𝓞 F) * w₁.asIdeal.inertiaDeg (𝓞 F) := by
    by_contra! h0
    have h0' : w₁.asIdeal.ramificationIdx (𝓞 F) * w₁.asIdeal.inertiaDeg (𝓞 F) = 0 := by omega
    rw [h0', mul_zero] at hmul; omega
  have hcard2 : {u : New.FinPlace (quadExtField F d) | u.below F = v}.ncard = 2 := by nlinarith
  have heq : ({w₁, w₂} : Set (New.FinPlace (quadExtField F d))) = {u | u.below F = v} :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair hne, hcard2]) hfin
  have ha₁_mem : a₁ ∈ ({w₁, w₂} : Set (New.FinPlace (quadExtField F d))) := by rw [heq]; exact ha₁
  rcases ha₁_mem with rfl | rfl
  · left; exact ⟨rfl, hσa.symm.trans hσ₁⟩
  · right; exact ⟨rfl, hσa.symm.trans (hσ₁ ▸ comap_quadExtGalAut_sq F hσ w₁)⟩

private lemma nonSplit_unique_above {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w w' : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hb : w'.below F = w.below F) : w' = w := by
  have : IsGalois F (quadExtField F d) := isGalois_quadExtField F d
  obtain ⟨τ, hτ⟩ := New.FinPlace.exists_gal_comap_eq (K := F) (L := quadExtField F d) hb.symm
  let pb := IntermediateField.adjoin.powerBasis (isIntegral_quadSqrt F d)
  have hgen : IntermediateField.AdjoinSimple.gen F (Rational.realQuadSqrt d) = quadExtSqrtMem F d :=
    Subtype.ext rfl
  have hsq : (τ (quadExtSqrtMem F d)) ^ 2 = (quadExtSqrtMem F d) ^ 2 := by
    rw [← map_pow, show (quadExtSqrtMem F d) ^ 2 = algebraMap F (quadExtField F d) (d : F) from
      Subtype.ext (by simpa [quadExtSqrtMem] using Rational.realQuadSqrt_sq d), τ.commutes]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · have hτ1 : τ = AlgEquiv.refl := AlgEquiv.coe_toAlgHom_injective (pb.algHom_ext (by
      change τ (IntermediateField.AdjoinSimple.gen F (Rational.realQuadSqrt d)) = _
      rw [hgen]; exact h))
    rw [hτ1] at hτ
    exact hτ.symm.trans (HeightOneSpectrum.ext (Ideal.comap_id _))
  · have hτ2 : τ = quadExtGalAut F d := AlgEquiv.coe_toAlgHom_injective (pb.algHom_ext (by
      change τ (IntermediateField.AdjoinSimple.gen F (Rational.realQuadSqrt d)) =
        quadExtGalAut F d (IntermediateField.AdjoinSimple.gen F (Rational.realQuadSqrt d))
      rw [hgen, hσ]; exact h))
    rw [hτ2] at hτ
    exact hτ.symm.trans hwσ

lemma mem_qbcWordUpExps_split_sum {d ℓ : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {𝔫 : (Ideal (𝓞 F))⁰}
    {g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid}} {L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}}
    {n : New.FinPlace (quadExtField F d) → ℕ} (hn : n ∈ qbcWordUpExps F g₀.1 L)
    {v : New.FinPlace F} {w₁ w₂ : New.FinPlace (quadExtField F d)}
    (hne : w₁ ≠ w₂) (hb₁ : w₁.below F = v) (hb₂ : w₂.below F = v)
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂) :
    n w₁ + n w₂ = qbcDownExp F g₀.1 L v := by
  have hgen (g : {g : QBCGen F d ℓ 𝔫 // g.IsValid})
      {x : New.FinPlace (quadExtField F d) → ℕ} (hx : x ∈ qbcGenUpExps F g.1) :
      x w₁ + x w₂ = qbcGenExpDown F g.1 v := by
    rcases g with ⟨g, hg⟩
    cases g with
    | splitTAdd u _ a₁ a₂ | splitUAdd u _ a₁ a₂ =>
      simp only [qbcGenUpExps, List.mem_cons, List.not_mem_nil, or_false] at hx
      by_cases huv : u = v
      · subst huv
        rcases split_pair_eq_of_valid F h2 hσ hne hb₁ hb₂ hwσ hg.2.1 hg.2.2.1 hg.2.2.2.1 with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hx with rfl | rfl <;> simp [qbcGenExpDown, hne, hne.symm]
      · have hw₁a₁ : w₁ ≠ a₁ := fun h ↦ huv (hb₁ ▸ h ▸ hg.2.1.symm)
        have hw₁a₂ : w₁ ≠ a₂ := fun h ↦ huv (hb₁ ▸ h ▸ hg.2.2.1.symm)
        have hw₂a₁ : w₂ ≠ a₁ := fun h ↦ huv (hb₂ ▸ h ▸ hg.2.1.symm)
        have hw₂a₂ : w₂ ≠ a₂ := fun h ↦ huv (hb₂ ▸ h ▸ hg.2.2.1.symm)
        rcases hx with rfl | rfl <;> simp [qbcGenExpDown, hw₁a₁, hw₁a₂, hw₂a₁, hw₂a₂, Ne.symm huv]
    | splitTMul u _ a₁ a₂ | splitUMul u _ a₁ a₂ =>
      simp only [qbcGenUpExps, List.mem_singleton] at hx; subst hx
      by_cases huv : u = v
      · subst huv
        rcases split_pair_eq_of_valid F h2 hσ hne hb₁ hb₂ hwσ hg.2.1 hg.2.2.1 hg.2.2.2.1 with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [qbcGenExpDown, hne, hne.symm]
      · have hw₁a₁ : w₁ ≠ a₁ := fun h ↦ huv (hb₁ ▸ h ▸ hg.2.1.symm)
        have hw₁a₂ : w₁ ≠ a₂ := fun h ↦ huv (hb₁ ▸ h ▸ hg.2.2.1.symm)
        have hw₂a₁ : w₂ ≠ a₁ := fun h ↦ huv (hb₂ ▸ h ▸ hg.2.1.symm)
        have hw₂a₂ : w₂ ≠ a₂ := fun h ↦ huv (hb₂ ▸ h ▸ hg.2.2.1.symm)
        simp [qbcGenExpDown, hw₁a₁, hw₁a₂, hw₂a₁, hw₂a₂, Ne.symm huv]
    | nonSplitT w _ =>
      simp only [qbcGenUpExps, List.mem_singleton] at hx; subst hx
      have hne1 : w₁ ≠ w := fun h ↦ not_split_and_nonSplit F h2 hσ hne hb₁ hb₂ hwσ (h ▸ hb₁) hg
      have hne2 : w₂ ≠ w := fun h ↦ not_split_and_nonSplit F h2 hσ hne hb₁ hb₂ hwσ (h ▸ hb₂) hg
      have hnev : v ≠ w.below F := fun h ↦ not_split_and_nonSplit F h2 hσ hne hb₁ hb₂ hwσ h.symm hg
      simp [qbcGenExpDown, hne1, hne2, hnev]
  have hlist (M : List {g : QBCGen F d ℓ 𝔫 // g.IsValid})
      {y : New.FinPlace (quadExtField F d) → ℕ} (hy : y ∈ qbcListUpExps F M) :
      y w₁ + y w₂ = (M.map fun g ↦ qbcGenExpDown F g.1 v).sum := by
    induction M generalizing y with
    | nil => simp only [qbcListUpExps, List.mem_singleton] at hy; subst hy; simp
    | cons a rest ih =>
      simp only [qbcListUpExps, addExpLists, List.mem_flatMap, List.mem_map] at hy
      obtain ⟨x, hx, z, hz, rfl⟩ := hy
      have h1 := hgen a hx; have h2' := ih hz
      simp only [List.map_cons, List.sum_cons]; omega
  simp only [qbcWordUpExps, addExpLists, List.mem_flatMap, List.mem_map] at hn
  obtain ⟨x, hx, y, hy, rfl⟩ := hn
  have h1 := hgen g₀ hx; have h2' := hlist L hy
  simp only [qbcDownExp]; omega

lemma mem_qbcWordUpExps_nonSplit_eq {d ℓ : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {𝔫 : (Ideal (𝓞 F))⁰}
    {g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid}} {L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}}
    {n : New.FinPlace (quadExtField F d) → ℕ} (hn : n ∈ qbcWordUpExps F g₀.1 L)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w) :
    n w = qbcDownExp F g₀.1 L (w.below F) := by
  have hgen (g : {g : QBCGen F d ℓ 𝔫 // g.IsValid})
      {x : New.FinPlace (quadExtField F d) → ℕ} (hx : x ∈ qbcGenUpExps F g.1) :
      x w = qbcGenExpDown F g.1 (w.below F) := by
    rcases g with ⟨g, hg⟩
    cases g with
    | splitTAdd v _ a₁ a₂ | splitUAdd v _ a₁ a₂ =>
      simp only [qbcGenUpExps, List.mem_cons, List.not_mem_nil, or_false] at hx
      have hnv : w.below F ≠ v := fun h ↦ not_split_and_nonSplit F h2 hσ hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 h hwσ
      rcases hx with rfl | rfl <;>
        simp [qbcGenExpDown, hnv, show w ≠ a₁ from fun h ↦ hnv (h ▸ hg.2.1),
          show w ≠ a₂ from fun h ↦ hnv (h ▸ hg.2.2.1)]
    | splitTMul v _ a₁ a₂ | splitUMul v _ a₁ a₂ =>
      simp only [qbcGenUpExps, List.mem_singleton] at hx; subst hx
      have hnv : w.below F ≠ v := fun h ↦ not_split_and_nonSplit F h2 hσ hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 h hwσ
      simp [qbcGenExpDown, hnv, show w ≠ a₁ from fun h ↦ hnv (h ▸ hg.2.1),
        show w ≠ a₂ from fun h ↦ hnv (h ▸ hg.2.2.1)]
    | nonSplitT w' _ =>
      simp only [qbcGenUpExps, List.mem_singleton] at hx; subst hx
      by_cases hwb : w.below F = w'.below F
      · have := nonSplit_unique_above F hσ hg hwb; subst this; simp [qbcGenExpDown]
      · simp [qbcGenExpDown, hwb, show w ≠ w' from fun h ↦ hwb (congrArg (fun u ↦ u.below F) h)]
  have hlist (M : List {g : QBCGen F d ℓ 𝔫 // g.IsValid})
      {y : New.FinPlace (quadExtField F d) → ℕ} (hy : y ∈ qbcListUpExps F M) :
      y w = (M.map fun g ↦ qbcGenExpDown F g.1 (w.below F)).sum := by
    induction M generalizing y with
    | nil => simp only [qbcListUpExps, List.mem_singleton] at hy; subst hy; simp
    | cons a rest ih =>
      simp only [qbcListUpExps, addExpLists, List.mem_flatMap, List.mem_map] at hy
      obtain ⟨x, hx, z, hz, rfl⟩ := hy
      simp only [List.map_cons, List.sum_cons, hgen a hx, ih hz]
  simp only [qbcWordUpExps, addExpLists, List.mem_flatMap, List.mem_map] at hn
  obtain ⟨x, hx, y, hy, rfl⟩ := hn
  simp only [qbcDownExp, hgen g₀ hx, hlist L hy]

lemma mem_qbcWordUpExps_splitUMul_pos {d ℓ : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {v₀ : New.FinPlace F} (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal)
    {w₁ w₂ : New.FinPlace (quadExtField F d)}
    (hg₀ : (QBCGen.splitUMul (F := F) (d := d) (ℓ := ℓ) (𝔫 := 𝔫) v₀ hv₀ w₁ w₂).IsValid)
    (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid})
    {n : New.FinPlace (quadExtField F d) → ℕ}
    (hn : n ∈ qbcWordUpExps F (.splitUMul v₀ hv₀ w₁ w₂) L) :
    1 ≤ n w₁ ∧ 1 ≤ n w₂ := by
  simp only [qbcWordUpExps, qbcGenUpExps, addExpLists, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_map] at hn
  obtain ⟨y, _, rfl⟩ := hn
  exact ⟨by simp [hg₀.1], by simp [hg₀.1.symm]⟩

end WordLocalAndExps

end Lib.HilbertGalois
