module

public import Lib.HilbertGalois.Quaternion.OddDetVanishing
public import Lib.HilbertGalois.Quaternion.QuadRamLevel
public import Lib.HilbertModularForms.Newforms.LocalCentralChar
import Lib.HilbertModularForms.Newforms.DescentAux
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Lemma

/-!
# Pointwise level characterization and pure-tensor adelic test functions

Provides:
* `map_adeleEvalRingHom_singlePlaceGL_self`, `map_adeleEvalRingHom_singlePlaceGL_ne`,
  `singlePlaceGL_comm_of_ne`.
* `mem_localK1_iff`, `localK1_eq_localIntGL_of_not_dvd`, `mem_K1_iff_forall_evalAt`,
  `isOpen_localK1`, `isCompact_localK1`.
* `localQuadRamSubgroup`, `not_dvd_of_mem_quadRamSet`, `mem_quadRamBaseSubgroup_iff_forall_evalAt`.
* `IsLocalTestFn`, `pureTensorGL2`, `pureTensorGL2_mono`, `prodSinglePlaceGL_exists`, and
  `isGL2TestFn_pureTensorGL2`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

section LocalK1

variable {K : Type} [Field K] [NumberField K]

lemma map_adeleEvalRingHom_singlePlaceGL_self (v : New.FinPlace K)
    (g : GL (Fin 2) (New.LocField v)) :
    Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) (singlePlaceGL v g) = g :=
  Units.ext <| Matrix.ext fun i j ↦ singlePlaceGL_apply_self v g i j

lemma map_adeleEvalRingHom_singlePlaceGL_ne {v u : New.FinPlace K} (h : u ≠ v)
    (g : GL (Fin 2) (New.LocField v)) :
    Matrix.GeneralLinearGroup.map (adeleEvalRingHom u) (singlePlaceGL v g) = 1 :=
  Units.ext <| Matrix.ext fun i j ↦ by
    change ((singlePlaceGL v g : GL (Fin 2) (New.𝔸f K)) : Matrix (Fin 2) (Fin 2) (New.𝔸f K)) i j u =
      (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j
    rw [singlePlaceGL_apply_ne v g i j h]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

lemma singlePlaceGL_comm_of_ne {v₁ v₂ : New.FinPlace K} (hne : v₁ ≠ v₂)
    (g₁ : GL (Fin 2) (New.LocField v₁)) (g₂ : GL (Fin 2) (New.LocField v₂)) :
    singlePlaceGL v₁ g₁ * singlePlaceGL v₂ g₂ = singlePlaceGL v₂ g₂ * singlePlaceGL v₁ g₁ := by
  refine Units.ext <| Matrix.ext fun i j ↦ FiniteAdeleRing.ext K fun u ↦ ?_
  have heq : Matrix.GeneralLinearGroup.map (adeleEvalRingHom u)
      (singlePlaceGL v₁ g₁ * singlePlaceGL v₂ g₂) =
      Matrix.GeneralLinearGroup.map (adeleEvalRingHom u)
        (singlePlaceGL v₂ g₂ * singlePlaceGL v₁ g₁) := by
    rw [map_mul, map_mul]
    by_cases h1 : u = v₁
    · subst h1
      rw [map_adeleEvalRingHom_singlePlaceGL_ne hne, mul_one, one_mul]
    · rw [map_adeleEvalRingHom_singlePlaceGL_ne h1, one_mul, mul_one]
  exact congrFun (congrFun (congrArg (fun M : GL (Fin 2) (New.LocField u) ↦ M.1) heq) i) j

lemma mem_localIntGL_iff_val_le_one (v : New.FinPlace K) (g : GL (Fin 2) (New.LocField v)) :
    g ∈ New.localIntGL (Fin 2) v ↔
      (∀ i j, Valued.v (g.1 i j) ≤ 1) ∧ (∀ i j, Valued.v (g⁻¹.1 i j) ≤ 1) := by
  rw [New.mem_intGL]
  simp [New.mem_LocInt]

lemma mem_localK1_iff (𝔫 : (Ideal (𝓞 K))⁰) (v : New.FinPlace K)
    (g : GL (Fin 2) (New.LocField v)) :
    g ∈ localK1 𝔫 v ↔
      g ∈ New.localIntGL (Fin 2) v ∧
      Valued.v (g.1 1 0) ≤
        WithZero.exp (-(FractionalIdeal.count K v (𝔫.1 : FractionalIdeal (𝓞 K)⁰ K))) ∧
      Valued.v (g.1 1 1 - 1) ≤
        WithZero.exp (-(FractionalIdeal.count K v (𝔫.1 : FractionalIdeal (𝓞 K)⁰ K))) := by
  rw [localK1, Subgroup.mem_comap, K1, mem_level1_iff, mem_localIntGL_iff_val_le_one]
  constructor
  · rintro ⟨hg, hginv, h10, h11⟩
    refine ⟨⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, ?_, ?_⟩
    · have h := (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mp
        (mem_integralAdeles.mp (hg i j) v)
      rwa [singlePlaceGL_apply_self] at h
    · have h := (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mp
        (mem_integralAdeles.mp (hginv i j) v)
      rw [← map_inv (singlePlaceGL v) g, singlePlaceGL_apply_self] at h
      exact h
    · have h := mem_completedIdeal_iff_forall_val.mp h10 v
      simpa [singlePlaceGL_apply_self] using h
    · have h := mem_completedIdeal_iff_forall_val.mp h11 v
      simpa [singlePlaceGL_apply_self] using h
  · rintro ⟨⟨hg, hginv⟩, h10, h11⟩
    have hent : ∀ i j, ((singlePlaceGL v g : GL (Fin 2) (New.𝔸f K)) :
        Matrix (Fin 2) (Fin 2) (New.𝔸f K)) i j ∈ integralAdeles (𝓞 K) K := fun i j ↦ by
      rw [mem_integralAdeles]; intro u
      rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      by_cases hu : u = v
      · subst hu; rw [singlePlaceGL_apply_self]; exact hg i j
      · rw [singlePlaceGL_apply_ne v g i j hu]; split_ifs <;> simp
    have hinv_ent : ∀ i j, (((singlePlaceGL v g)⁻¹ : GL (Fin 2) (New.𝔸f K)) :
        Matrix (Fin 2) (Fin 2) (New.𝔸f K)) i j ∈ integralAdeles (𝓞 K) K := fun i j ↦ by
      rw [← map_inv (singlePlaceGL v) g, mem_integralAdeles]; intro u
      rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      by_cases hu : u = v
      · subst hu; rw [singlePlaceGL_apply_self]; exact hginv i j
      · rw [singlePlaceGL_apply_ne v g⁻¹ i j hu]; split_ifs <;> simp
    refine ⟨hent, hinv_ent, mem_completedIdeal_iff_forall_val.mpr fun u ↦ ?_,
      mem_completedIdeal_iff_forall_val.mpr fun u ↦ ?_⟩
    · change Valued.v (((singlePlaceGL v g : GL (Fin 2) (New.𝔸f K)) :
        Matrix (Fin 2) (Fin 2) (New.𝔸f K)) 1 0 u) ≤ _
      by_cases hu : u = v
      · subst hu; rw [singlePlaceGL_apply_self]; exact h10
      · rw [singlePlaceGL_apply_ne v g 1 0 hu]; simp
    · change Valued.v (((singlePlaceGL v g : GL (Fin 2) (New.𝔸f K)) :
        Matrix (Fin 2) (Fin 2) (New.𝔸f K)) 1 1 u - 1) ≤ _
      by_cases hu : u = v
      · subst hu; rw [singlePlaceGL_apply_self]; exact h11
      · rw [singlePlaceGL_apply_ne v g 1 1 hu]; simp

lemma localK1_eq_localIntGL_of_not_dvd (𝔫 : (Ideal (𝓞 K))⁰) {v : New.FinPlace K}
    (hv : ¬ v.asIdeal ∣ 𝔫.1) : localK1 𝔫 v = New.localIntGL (Fin 2) v := by
  ext g
  rw [mem_localK1_iff, count_eq_zero_of_not_dvd hv, neg_zero, WithZero.exp_zero]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_, ?_⟩⟩
  · exact ((mem_localIntGL_iff_val_le_one v g).mp h).1 1 0
  · exact (Valuation.map_sub _ _ _).trans (max_le (((mem_localIntGL_iff_val_le_one v g).mp h).1 1 1)
      (by simp))

lemma mem_K1_iff_forall_evalAt (𝔫 : (Ideal (𝓞 K))⁰) (g : GL (Fin 2) (New.𝔸f K)) :
    g ∈ K1 𝔫 ↔ ∀ v : New.FinPlace K,
      Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) g ∈ localK1 𝔫 v := by
  constructor
  · intro hg v
    rw [mem_localK1_iff, mem_localIntGL_iff_val_le_one]
    obtain ⟨h1, h2, h10, h11⟩ := mem_level1_iff.mp hg
    refine ⟨⟨fun i j ↦ (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mp
        (mem_integralAdeles.mp (h1 i j) v),
      fun i j ↦ ?_⟩,
      mem_completedIdeal_iff_forall_val.mp h10 v,
      mem_completedIdeal_iff_forall_val.mp h11 v⟩
    have hi := (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mp
      (mem_integralAdeles.mp (h2 i j) v)
    rw [← map_inv (Matrix.GeneralLinearGroup.map (adeleEvalRingHom v)) g]
    exact hi
  · intro h
    refine mem_K1_of_pointwise fun v ↦ ⟨𝔫, singlePlaceGL v (Matrix.GeneralLinearGroup.map
        (adeleEvalRingHom v) g), h v, le_rfl,
      fun i j ↦ (singlePlaceGL_apply_self v
        (Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) g) i j).symm, fun i j ↦ ?_⟩
    rw [← map_inv (singlePlaceGL v), singlePlaceGL_apply_self]
    rfl

lemma isOpen_localK1 (𝔫 : (Ideal (𝓞 K))⁰) (v : New.FinPlace K) :
    IsOpen (localK1 𝔫 v : Set (GL (Fin 2) (New.LocField v))) := by
  have hle : localPrincipalCong v (FractionalIdeal.count K v
      (𝔫.1 : FractionalIdeal (𝓞 K)⁰ K)).toNat ≤ localK1 𝔫 v := fun g hg ↦ by
    obtain ⟨h1, h2, hcong⟩ := mem_localPrincipalCong_iff.mp hg
    have hnn : 0 ≤ FractionalIdeal.count K v (𝔫.1 : FractionalIdeal (𝓞 K)⁰ K) :=
      FractionalIdeal.count_coeIdeal_nonneg K v 𝔫.1
    have hcast : ((FractionalIdeal.count K v (𝔫.1 : FractionalIdeal (𝓞 K)⁰ K)).toNat : ℤ) =
        FractionalIdeal.count K v (𝔫.1 : FractionalIdeal (𝓞 K)⁰ K) := Int.toNat_of_nonneg hnn
    rw [mem_localK1_iff, mem_localIntGL_iff_val_le_one]
    refine ⟨⟨fun i j ↦ (New.mem_LocInt).mp (h1 i j), fun i j ↦ (New.mem_LocInt).mp (h2 i j)⟩,
      ?_, ?_⟩
    · simpa [hcast] using hcong 1 0
    · simpa [hcast] using hcong 1 1
  exact Subgroup.isOpen_mono hle (isOpen_localPrincipalCong v _)

lemma isCompact_localK1 (𝔫 : (Ideal (𝓞 K))⁰) (v : New.FinPlace K) :
    IsCompact (localK1 𝔫 v : Set (GL (Fin 2) (New.LocField v))) :=
  (New.isCompact_localIntGL v).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ (isOpen_localK1 𝔫 v)) fun _ h ↦ (mem_localK1_iff 𝔫 v _).mp h |>.1

end LocalK1

section LocalQuadRam

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- Local component of `quadRamBaseSubgroup F d 𝔫` at a finite place `v` of `F`. -/
def localQuadRamSubgroup (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (v : New.FinPlace F) :
    Subgroup (GL (Fin 2) (New.LocField v)) :=
  if v ∈ quadRamSet F d then localRamBaseSubgroup v else localK1 𝔫 v

lemma not_dvd_of_mem_quadRamSet {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    {𝔫 : (Ideal (𝓞 F))⁰}
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    {v : New.FinPlace F} (hv : v ∈ quadRamSet F d) : ¬ v.asIdeal ∣ 𝔫.1 := by
  intro hdvd
  obtain ⟨w₁, w₂, hne, hb₁, hb₂, -⟩ := hsplit_n v hdvd
  obtain ⟨w, rfl, he⟩ := hv
  have : IsGalois F (quadExtField F d) := isGalois_quadExtField F d
  have hmul := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F) w
  rw [h2, he] at hmul
  have hfin : {u : New.FinPlace (quadExtField F d) | u.below F = w.below F}.Finite :=
    Set.finite_of_ncard_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmul; omega
  have hcard_ge : 2 ≤ {u : New.FinPlace (quadExtField F d) | u.below F = w.below F}.ncard := by
    have hsub : ({w₁, w₂} : Set (New.FinPlace (quadExtField F d))) ⊆
        {u | u.below F = w.below F} := by
      rintro u (rfl | rfl) <;> assumption
    exact (Set.ncard_pair hne) ▸ Set.ncard_le_ncard hsub hfin
  have hf_pos : 0 < w.asIdeal.inertiaDeg (𝓞 F) := Ideal.inertiaDeg_pos w.asIdeal (𝓞 F)
  nlinarith

lemma mem_quadRamBaseSubgroup_iff_forall_evalAt {d : ℕ}
    (h2 : Module.finrank F (quadExtField F d) = 2) {𝔫 : (Ideal (𝓞 F))⁰}
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (g : GL (Fin 2) (New.𝔸f F)) :
    g ∈ quadRamBaseSubgroup F d 𝔫 ↔
      ∀ v : New.FinPlace F,
        Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) g ∈ localQuadRamSubgroup F d 𝔫 v := by
  rw [quadRamBaseSubgroup, Subgroup.mem_inf, mem_K1_iff_forall_evalAt]
  simp only [Subgroup.mem_iInf, Subgroup.mem_comap, localQuadRamSubgroup]
  constructor
  · rintro ⟨hK1, hram⟩ v
    by_cases hv : v ∈ quadRamSet F d
    · simp only [hv, ↓reduceIte]; exact hram v hv
    · simp only [hv, ↓reduceIte]; exact hK1 v
  · intro hall
    refine ⟨fun v ↦ ?_, fun v hv ↦ ?_⟩
    · by_cases hv : v ∈ quadRamSet F d
      · have hmem : Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) g ∈
            localRamBaseSubgroup v := by
          have hv' := hall v; simp only [hv, ↓reduceIte] at hv'; exact hv'
        rw [localK1_eq_localIntGL_of_not_dvd 𝔫 (not_dvd_of_mem_quadRamSet F h2 hsplit_n hv)]
        obtain ⟨u₀, -, hu₀⟩ := hmem
        exact ⟨u₀, hu₀⟩
      · have hv' := hall v; simp only [hv, ↓reduceIte] at hv'; exact hv'
    · have hv' := hall v; have hv'' : v ∈ quadRamSet F d := hv
      simp only [hv'', ↓reduceIte] at hv'; exact hv'

end LocalQuadRam

section PureTensor

variable {K : Type} [Field K] [NumberField K]

/-- Local `U`-bi-invariant finitely-supported test function predicate on `GL₂(K_v)`. -/
def IsLocalTestFn {v : New.FinPlace K} (U : Subgroup (GL (Fin 2) (New.LocField v)))
    (φ : GL (Fin 2) (New.LocField v) → ℂ) : Prop :=
  (∀ u ∈ U, ∀ g, φ (u * g) = φ g) ∧ (∀ u ∈ U, ∀ g, φ (g * u) = φ g) ∧
    Set.Finite {q : GL (Fin 2) (New.LocField v) ⧸ U | φ q.out ≠ 0}

/-- Pure-tensor adelic test function on `GL₂(𝔸_K^f)` supported inside `K_loc v` outside `S`. -/
def pureTensorGL2
    (K_loc : ∀ v : New.FinPlace K, Subgroup (GL (Fin 2) (New.LocField v)))
    (S : Finset (New.FinPlace K))
    (f : ∀ v : New.FinPlace K, GL (Fin 2) (New.LocField v) → ℂ)
    (g : GL (Fin 2) (New.𝔸f K)) : ℂ :=
  if ∀ v ∉ S, Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) g ∈ K_loc v then
    ∏ v ∈ S, f v (Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) g)
  else 0

lemma pureTensorGL2_mono
    (K_loc : ∀ v : New.FinPlace K, Subgroup (GL (Fin 2) (New.LocField v)))
    {S S' : Finset (New.FinPlace K)} (hSS' : S ⊆ S')
    (f : ∀ v : New.FinPlace K, GL (Fin 2) (New.LocField v) → ℂ)
    (hf : ∀ v ∈ S', v ∉ S → ∀ x, f v x = if x ∈ K_loc v then 1 else 0) :
    pureTensorGL2 K_loc S' f = pureTensorGL2 K_loc S f := by
  ext g; simp only [pureTensorGL2]
  by_cases hS : ∀ v ∉ S, Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) g ∈ K_loc v
  · have hS' : ∀ v ∉ S', Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) g ∈ K_loc v :=
      fun v hv ↦ hS v fun hmem ↦ hv (hSS' hmem)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hS' h, ite_eq_left_iff.mpr fun h ↦ absurd hS h]
    refine (Finset.prod_subset hSS' fun v hvS' hvS ↦ ?_).symm
    rw [hf v hvS' hvS, ite_eq_left_iff.mpr fun h ↦ absurd (hS v hvS) h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS]
    split_ifs with hS'
    · push Not at hS
      obtain ⟨v, hvS, hvnot⟩ := hS
      have hvS' : v ∈ S' := by_contra fun hnot ↦ hvnot (hS' v hnot)
      exact Finset.prod_eq_zero hvS' (by rw [hf v hvS' hvS, ite_eq_right_iff.mpr fun h ↦ absurd h hvnot])
    · rfl

lemma prodSinglePlaceGL_exists (S : Finset (New.FinPlace K))
    (a : ∀ v : New.FinPlace K, GL (Fin 2) (New.LocField v)) :
    ∃ x : GL (Fin 2) (New.𝔸f K),
      (∀ v ∈ S, Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) x = a v) ∧
      (∀ v ∉ S, Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) x = 1) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, fun v _ ↦ by simp⟩
  | @insert w s hw ih =>
    obtain ⟨x, hx_in, hx_out⟩ := ih
    refine ⟨singlePlaceGL w (a w) * x, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · rw [map_mul]
      rcases Finset.mem_insert.mp hv with rfl | hvs
      · rw [map_adeleEvalRingHom_singlePlaceGL_self, hx_out v hw, mul_one]
      · have hne : v ≠ w := fun h ↦ hw (h ▸ hvs)
        rw [map_adeleEvalRingHom_singlePlaceGL_ne hne, one_mul, hx_in v hvs]
    · have hne : v ≠ w := fun h ↦ hv (h ▸ Finset.mem_insert_self w s)
      have hns : v ∉ s := fun h ↦ hv (Finset.mem_insert_of_mem h)
      rw [map_mul, map_adeleEvalRingHom_singlePlaceGL_ne hne, hx_out v hns, one_mul]

lemma isGL2TestFn_pureTensorGL2
    {L : Subgroup (GL (Fin 2) (New.𝔸f K))}
    {K_loc : ∀ v : New.FinPlace K, Subgroup (GL (Fin 2) (New.LocField v))}
    (hL : ∀ g, g ∈ L ↔ ∀ v, Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) g ∈ K_loc v)
    (S : Finset (New.FinPlace K))
    {f : ∀ v : New.FinPlace K, GL (Fin 2) (New.LocField v) → ℂ}
    (hf : ∀ v ∈ S, IsLocalTestFn (K_loc v) (f v)) :
    IsGL2TestFn L (pureTensorGL2 K_loc S f) := by
  refine ⟨fun u hu g ↦ ?_, fun u hu g ↦ ?_, ?_⟩
  · have hu' := (hL u).mp hu
    simp only [pureTensorGL2, map_mul]
    have hiff : (∀ v ∉ S, Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) u *
        Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) g ∈ K_loc v) ↔
        (∀ v ∉ S, Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) g ∈ K_loc v) :=
      forall₂_congr fun v _ ↦ (K_loc v).mul_mem_cancel_left (hu' v)
    simp only [hiff]
    split_ifs
    · exact Finset.prod_congr rfl fun v hv ↦ (hf v hv).1 _ (hu' v) _
    · rfl
  · have hu' := (hL u).mp hu
    simp only [pureTensorGL2, map_mul]
    have hiff : (∀ v ∉ S, Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) g *
        Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) u ∈ K_loc v) ↔
        (∀ v ∉ S, Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) g ∈ K_loc v) :=
      forall₂_congr fun v _ ↦ (K_loc v).mul_mem_cancel_right (hu' v)
    simp only [hiff]
    split_ifs
    · exact Finset.prod_congr rfl fun v hv ↦ (hf v hv).2.1 _ (hu' v) _
    · rfl
  · let ι : (GL (Fin 2) (New.𝔸f K) ⧸ L) → ∀ v : S, GL (Fin 2) (New.LocField v.1) ⧸ K_loc v.1 :=
      fun q v ↦ QuotientGroup.mk (Matrix.GeneralLinearGroup.map (adeleEvalRingHom v.1) q.out)
    let T : Set (∀ v : S, GL (Fin 2) (New.LocField v.1) ⧸ K_loc v.1) :=
      Set.univ.pi fun v ↦ {r | f v.1 r.out ≠ 0}
    have hT : T.Finite := Set.Finite.pi fun v ↦ (hf v.1 v.2).2.2
    have hsub : {q : GL (Fin 2) (New.𝔸f K) ⧸ L | pureTensorGL2 K_loc S f q.out ≠ 0} ⊆
        ι ⁻¹' T := fun q hq v _ ↦ by
      have hout : ∀ w ∉ S, Matrix.GeneralLinearGroup.map (adeleEvalRingHom w) q.out ∈ K_loc w := by
        by_contra h; exact hq (by simp [pureTensorGL2, h])
      have hprod : ∏ w ∈ S, f w (Matrix.GeneralLinearGroup.map (adeleEvalRingHom w) q.out) ≠ 0 := by
        change (if ∀ w ∉ S, Matrix.GeneralLinearGroup.map (adeleEvalRingHom w) q.out ∈ K_loc w
          then ∏ w ∈ S, f w (Matrix.GeneralLinearGroup.map (adeleEvalRingHom w) q.out) else 0) ≠ 0 at hq
        rwa [ite_eq_left_iff.mpr fun h ↦ absurd hout h] at hq
      have hv_ne : f v.1 (Matrix.GeneralLinearGroup.map (adeleEvalRingHom v.1) q.out) ≠ 0 :=
        Finset.prod_ne_zero_iff.mp hprod v.1 v.2
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (K_loc v.1)
        (Matrix.GeneralLinearGroup.map (adeleEvalRingHom v.1) q.out)
      change f v.1 (ι q v).out ≠ 0
      dsimp only [ι]
      rwa [hk, (hf v.1 v.2).2.1 k.1 k.2]
    have hinj : Set.InjOn ι {q | pureTensorGL2 K_loc S f q.out ≠ 0} := fun q₁ hq₁ q₂ hq₂ heq ↦ by
      have ho1 : ∀ w ∉ S, Matrix.GeneralLinearGroup.map (adeleEvalRingHom w) q₁.out ∈ K_loc w := by
        by_contra h; exact hq₁ (by simp [pureTensorGL2, h])
      have ho2 : ∀ w ∉ S, Matrix.GeneralLinearGroup.map (adeleEvalRingHom w) q₂.out ∈ K_loc w := by
        by_contra h; exact hq₂ (by simp [pureTensorGL2, h])
      rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂]
      refine QuotientGroup.eq.mpr ((hL _).mpr fun v ↦ ?_)
      rw [map_mul, map_inv]
      by_cases hv : v ∈ S
      · exact QuotientGroup.eq.mp (congrFun heq ⟨v, hv⟩)
      · exact (K_loc v).mul_mem ((K_loc v).inv_mem (ho1 v hv)) (ho2 v hv)
    exact Set.Finite.of_finite_image (hT.subset (Set.image_subset_iff.mpr hsub)) hinj

end PureTensor

end Lib.HilbertGalois
