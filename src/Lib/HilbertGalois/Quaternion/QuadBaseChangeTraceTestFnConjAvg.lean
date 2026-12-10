module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsBase
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsCentral
public import Lib.HilbertGalois.Quaternion.SubLevelTraceBase
import Lib.HilbertModularForms.Newforms.DescentAux
import Mathlib.Tactic.Lemma

/-!
# Factorization of `quadRamConjAvg` on pure tensors

Provides:
* `localQuadRamCore`, `mem_quadRamCore_iff_forall_evalAt`, `localK1_quadRamModulus_eq_of_not_mem`,
  `localQuadRamCore_conj_mem`, `sq_mem_localQuadRamCore`.
* `LocalQuadRamQuot`, `quadRamQuotEquivProd`, `quadRamBaseQuotEquivProd`,
  `finite_localQuadRamQuot`, `relIndex_quadRamCore_eq_prod`.
* `localQuadRamConjAvg`, `quadRamConjAvg_pureTensorGL2`, `quadRamConjAvg_shift_scalar`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

section LocalCore

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- Local ramified core subgroup `K''_v = localK1 𝔪 v ⊓ localQuadRamSubgroup F d 𝔫 v`. -/
def localQuadRamCore (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (v : New.FinPlace F) :
    Subgroup (GL (Fin 2) (New.LocField v)) :=
  localK1 (quadRamModulus F d 𝔫) v ⊓ localQuadRamSubgroup F d 𝔫 v

lemma mem_quadRamCore_iff_forall_evalAt {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    {𝔫 : (Ideal (𝓞 F))⁰}
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (g : GL (Fin 2) (New.𝔸f F)) :
    g ∈ quadRamCore F d 𝔫 ↔
      ∀ v : New.FinPlace F,
        Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) g ∈ localQuadRamCore F d 𝔫 v := by
  rw [quadRamCore, Subgroup.mem_inf, mem_K1_iff_forall_evalAt,
    mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n, ← forall_and]
  rfl

lemma localK1_quadRamModulus_eq_of_not_mem {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    {v : New.FinPlace F} (hv : v ∉ quadRamSet F d) :
    localK1 (quadRamModulus F d 𝔫) v = localK1 𝔫 v := by
  have hcnt : FractionalIdeal.count F v ((quadRamModulus F d 𝔫).1 : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.count F v (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hprod : ((quadRamModulus F d 𝔫).1 : FractionalIdeal (𝓞 F)⁰ F) =
        (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) *
          ((prodIdeal (quadRamSet_finite F d).toFinset).1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [quadRamModulus, Submonoid.coe_mul, FractionalIdeal.coeIdeal_mul]
    rw [hprod, FractionalIdeal.count_mul _ _
      (FractionalIdeal.coeIdeal_ne_zero.mpr (ne_zero_ideal0 𝔫))
      (FractionalIdeal.coeIdeal_ne_zero.mpr (ne_zero_ideal0 _))]
    have hndvd : ¬ v.asIdeal ∣ (prodIdeal (quadRamSet_finite F d).toFinset).1 := by
      rw [show (prodIdeal (quadRamSet_finite F d).toFinset).1 =
        ∏ u ∈ (quadRamSet_finite F d).toFinset, u.asIdeal from Submonoid.coe_finsetProd _ _ _]
      intro h
      have hmem : ∃ u ∈ (quadRamSet_finite F d).toFinset, v.asIdeal ∣ u.asIdeal := by
        revert h; induction (quadRamSet_finite F d).toFinset using Finset.induction with
        | empty => intro h1; rw [Finset.prod_empty] at h1; exact absurd (isUnit_of_dvd_one h1) v.prime.not_isUnit
        | @insert a s has ih =>
          intro h1; rw [Finset.prod_insert has] at h1
          rcases v.prime.dvd_or_dvd h1 with ha | hs
          · exact ⟨a, Finset.mem_insert_self a s, ha⟩
          · obtain ⟨u, hu, hvu⟩ := ih hs; exact ⟨u, Finset.mem_insert_of_mem hu, hvu⟩
      obtain ⟨u, hu, hvu⟩ := hmem
      have hueq : u = v := HeightOneSpectrum.ext
        (u.isMaximal.eq_of_le v.isMaximal.ne_top (Ideal.dvd_iff_le.mp hvu))
      exact hv (hueq ▸ (quadRamSet_finite F d).mem_toFinset.mp hu)
    rw [(FractionalIdeal.count_coeIdeal_eq_zero_iff (ne_zero_ideal0 _)).mpr hndvd, add_zero]
  ext g; simp only [mem_localK1_iff, hcnt]

lemma localQuadRamSubgroup_eq_localK1_quadRamModulus_of_not_mem {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    {v : New.FinPlace F} (hv : v ∉ quadRamSet F d) :
    localQuadRamSubgroup F d 𝔫 v = localK1 (quadRamModulus F d 𝔫) v := by
  rw [localQuadRamSubgroup, ite_eq_right_iff.mpr fun h ↦ absurd h hv,
    localK1_quadRamModulus_eq_of_not_mem F 𝔫 hv]

lemma localQuadRamCore_eq_localK1_of_not_mem {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    {v : New.FinPlace F} (hv : v ∉ quadRamSet F d) :
    localQuadRamCore F d 𝔫 v = localK1 (quadRamModulus F d 𝔫) v := by
  rw [localQuadRamCore, localQuadRamSubgroup_eq_localK1_quadRamModulus_of_not_mem F 𝔫 hv, inf_idem]

lemma localQuadRamCore_conj_mem {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    {𝔫 : (Ideal (𝓞 F))⁰}
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (v : New.FinPlace F) {u k : GL (Fin 2) (New.LocField v)}
    (hu : u ∈ localK1 (quadRamModulus F d 𝔫) v) (hk : k ∈ localQuadRamCore F d 𝔫 v) :
    u * k * u⁻¹ ∈ localQuadRamCore F d 𝔫 v := by
  have huG : singlePlaceGL v u ∈ K1 (quadRamModulus F d 𝔫) :=
    (mem_K1_iff_forall_evalAt _ _).mpr fun v' ↦ by
      by_cases h : v' = v
      · subst h; rwa [map_adeleEvalRingHom_singlePlaceGL_self]
      · rw [map_adeleEvalRingHom_singlePlaceGL_ne h]; exact one_mem _
  have hkG : singlePlaceGL v k ∈ quadRamCore F d 𝔫 :=
    (mem_quadRamCore_iff_forall_evalAt F h2 hsplit_n _).mpr fun v' ↦ by
      by_cases h : v' = v
      · subst h; rwa [map_adeleEvalRingHom_singlePlaceGL_self]
      · rw [map_adeleEvalRingHom_singlePlaceGL_ne h]; exact one_mem _
  have hc := (mem_quadRamCore_iff_forall_evalAt F h2 hsplit_n _).mp
    (quadRamCore_conj_mem F d 𝔫 huG hkG) v
  simpa [map_mul, map_inv, map_adeleEvalRingHom_singlePlaceGL_self] using hc

lemma sq_mem_localQuadRamCore {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    {𝔫 : (Ideal (𝓞 F))⁰}
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (v : New.FinPlace F) {u : GL (Fin 2) (New.LocField v)}
    (hu : u ∈ localK1 (quadRamModulus F d 𝔫) v) :
    u ^ 2 ∈ localQuadRamCore F d 𝔫 v := by
  have huG : singlePlaceGL v u ∈ K1 (quadRamModulus F d 𝔫) :=
    (mem_K1_iff_forall_evalAt _ _).mpr fun v' ↦ by
      by_cases h : v' = v
      · subst h; rwa [map_adeleEvalRingHom_singlePlaceGL_self]
      · rw [map_adeleEvalRingHom_singlePlaceGL_ne h]; exact one_mem _
  have hsq := (mem_quadRamCore_iff_forall_evalAt F h2 hsplit_n _).mp (sq_mem_quadRamCore F d 𝔫 huG) v
  simpa [map_pow, map_adeleEvalRingHom_singlePlaceGL_self] using hsq

omit [Algebra F New.Ω] in
def pointwiseQuotEquivProd
    {G H : Subgroup (GL (Fin 2) (New.𝔸f F))}
    {G_loc H_loc : ∀ v : New.FinPlace F, Subgroup (GL (Fin 2) (New.LocField v))}
    (R : Finset (New.FinPlace F))
    (hG : ∀ g, g ∈ G ↔ ∀ v, Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) g ∈ G_loc v)
    (hH : ∀ g, g ∈ H ↔ ∀ v, Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) g ∈ H_loc v)
    (hout : ∀ v ∉ R, G_loc v ≤ H_loc v) :
    (G ⧸ H.subgroupOf G) ≃ ∀ v : R, G_loc v.1 ⧸ (H_loc v.1).subgroupOf (G_loc v.1) where
  toFun := Quotient.lift (fun u v ↦ QuotientGroup.mk
      ⟨Matrix.GeneralLinearGroup.map (adeleEvalRingHom v.1) u.1, (hG u.1).mp u.2 v.1⟩)
    fun a b h ↦ funext fun v ↦ QuotientGroup.eq.mpr (by
      have hcore : a.1⁻¹ * b.1 ∈ H := (QuotientGroup.leftRel_apply (s := H.subgroupOf G)).mp h
      change ((Matrix.GeneralLinearGroup.map (adeleEvalRingHom v.1) a.1)⁻¹ *
        Matrix.GeneralLinearGroup.map (adeleEvalRingHom v.1) b.1) ∈ H_loc v.1
      simpa [map_mul, map_inv] using (hH _).mp hcore v.1)
  invFun f :=
    let loc : ∀ v : New.FinPlace F, GL (Fin 2) (New.LocField v) := fun v ↦
      if hv : v ∈ R then (f ⟨v, hv⟩).out.1 else 1
    let g := (prodSinglePlaceGL_exists R loc).choose
    have hg := (prodSinglePlaceGL_exists R loc).choose_spec
    have hgG : g ∈ G := (hG g).mpr fun v ↦ by
      by_cases hv : v ∈ R
      · rw [hg.1 v hv]; simp only [loc, hv, ↓reduceDIte]; exact (f ⟨v, hv⟩).out.2
      · rw [hg.2 v hv]; exact one_mem _
    QuotientGroup.mk ⟨g, hgG⟩
  left_inv := Quotient.ind fun u ↦ by
    dsimp only
    let loc : ∀ v : New.FinPlace F, GL (Fin 2) (New.LocField v) := fun v ↦
      if hv : v ∈ R then (QuotientGroup.mk (s := (H_loc v).subgroupOf (G_loc v))
        ⟨Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) u.1, (hG u.1).mp u.2 v⟩).out.1 else 1
    let g := (prodSinglePlaceGL_exists R loc).choose
    have hg := (prodSinglePlaceGL_exists R loc).choose_spec
    refine QuotientGroup.eq.mpr ((hH _).mpr fun v ↦ ?_)
    change Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) (g⁻¹ * u.1) ∈ H_loc v
    rw [map_mul, map_inv]
    by_cases hv : v ∈ R
    · rw [hg.1 v hv]; simp only [loc, hv, ↓reduceDIte]
      have hout' := QuotientGroup.eq.mp (QuotientGroup.out_eq'
        (QuotientGroup.mk (s := (H_loc v).subgroupOf (G_loc v))
          ⟨Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) u.1, (hG u.1).mp u.2 v⟩))
      exact hout'
    · rw [hg.2 v hv, inv_one, one_mul]; exact hout v hv ((hG u.1).mp u.2 v)
  right_inv f := funext fun v ↦ by
    dsimp only
    let loc : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u) := fun u ↦
      if hu : u ∈ R then (f ⟨u, hu⟩).out.1 else 1
    have hg := (prodSinglePlaceGL_exists R loc).choose_spec
    rw [← QuotientGroup.out_eq' (f v)]
    refine QuotientGroup.eq.mpr ?_
    change (Matrix.GeneralLinearGroup.map (adeleEvalRingHom v.1)
      (prodSinglePlaceGL_exists R loc).choose)⁻¹ * (f v).out.1 ∈ H_loc v.1
    rw [hg.1 v.1 v.2]; simp only [loc, v.2, ↓reduceDIte, inv_mul_cancel]; exact one_mem _

/-- Local quotient `localK1 (quadRamModulus F d 𝔫) v ⧸ localQuadRamCore F d 𝔫 v`. -/
abbrev LocalQuadRamQuot (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (v : New.FinPlace F) : Type :=
  localK1 (quadRamModulus F d 𝔫) v ⧸
    (localQuadRamCore F d 𝔫 v).subgroupOf (localK1 (quadRamModulus F d 𝔫) v)

/-- Product bijection `QuadRamQuot F d 𝔫 ≃ ∀ v ∈ R, LocalQuadRamQuot F d 𝔫 v`. -/
def quadRamQuotEquivProd {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    {𝔫 : (Ideal (𝓞 F))⁰}
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂) :
    QuadRamQuot F d 𝔫 ≃
      ∀ v : (quadRamSet_finite F d).toFinset, LocalQuadRamQuot F d 𝔫 v.1 :=
  pointwiseQuotEquivProd F (quadRamSet_finite F d).toFinset
    (mem_K1_iff_forall_evalAt (quadRamModulus F d 𝔫))
    (mem_quadRamCore_iff_forall_evalAt F h2 hsplit_n)
    fun v hv ↦ by
      rw [localQuadRamCore_eq_localK1_of_not_mem F 𝔫 ((quadRamSet_finite F d).mem_toFinset.not.mp hv)]

/-- Product bijection for `K_ram ⧸ K''`. -/
def quadRamBaseQuotEquivProd {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    {𝔫 : (Ideal (𝓞 F))⁰}
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂) :
    (quadRamBaseSubgroup F d 𝔫 ⧸
      (quadRamCore F d 𝔫).subgroupOf (quadRamBaseSubgroup F d 𝔫)) ≃
      ∀ v : (quadRamSet_finite F d).toFinset,
        localQuadRamSubgroup F d 𝔫 v.1 ⧸
          (localQuadRamCore F d 𝔫 v.1).subgroupOf (localQuadRamSubgroup F d 𝔫 v.1) :=
  pointwiseQuotEquivProd F (quadRamSet_finite F d).toFinset
    (mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n)
    (mem_quadRamCore_iff_forall_evalAt F h2 hsplit_n)
    fun v hv ↦ by
      have hv' := (quadRamSet_finite F d).mem_toFinset.not.mp hv
      rw [localQuadRamCore_eq_localK1_of_not_mem F 𝔫 hv',
        localQuadRamSubgroup_eq_localK1_quadRamModulus_of_not_mem F 𝔫 hv']

lemma finite_localQuadRamQuot {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    {𝔫 : (Ideal (𝓞 F))⁰}
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    {v : New.FinPlace F} (hv : v ∈ quadRamSet F d) :
    Finite (LocalQuadRamQuot F d 𝔫 v) := by
  have hfinP : Finite (∀ u : (quadRamSet_finite F d).toFinset, LocalQuadRamQuot F d 𝔫 u.1) :=
    Finite.of_equiv _ (quadRamQuotEquivProd F h2 hsplit_n)
  exact Finite.of_surjective
    (fun f : ∀ u : (quadRamSet_finite F d).toFinset, LocalQuadRamQuot F d 𝔫 u.1 ↦
      f ⟨v, (quadRamSet_finite F d).mem_toFinset.mpr hv⟩)
    fun q ↦ ⟨fun u ↦ if h : u.1 = v then h ▸ q else QuotientGroup.mk 1, by simp⟩

lemma relIndex_quadRamCore_eq_prod {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    {𝔫 : (Ideal (𝓞 F))⁰}
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂) :
    ((quadRamCore F d 𝔫).relIndex (quadRamBaseSubgroup F d 𝔫) : ℂ) =
      ∏ v ∈ (quadRamSet_finite F d).toFinset,
        (Nat.card (localRamBaseSubgroup v ⧸
          (localQuadRamCore F d 𝔫 v).subgroupOf (localRamBaseSubgroup v)) : ℂ) := by
  have hfin_G := finite_quadRamBaseQuot F d 𝔫
  have hfin_P := Finite.of_equiv _ (quadRamBaseQuotEquivProd F h2 hsplit_n)
  have hfin_loc (v : (quadRamSet_finite F d).toFinset) :=
    Finite.of_surjective (fun f : ∀ u : (quadRamSet_finite F d).toFinset,
      localQuadRamSubgroup F d 𝔫 u.1 ⧸
        (localQuadRamCore F d 𝔫 u.1).subgroupOf (localQuadRamSubgroup F d 𝔫 u.1) ↦ f v)
      fun q ↦ ⟨fun u ↦ if h : u = v then h ▸ q else QuotientGroup.mk 1, by simp⟩
  let _ := fun v : (quadRamSet_finite F d).toFinset ↦ Fintype.ofFinite
    (localQuadRamSubgroup F d 𝔫 v.1 ⧸
      (localQuadRamCore F d 𝔫 v.1).subgroupOf (localQuadRamSubgroup F d 𝔫 v.1))
  rw [Subgroup.relIndex, Subgroup.index_eq_card,
    Nat.card_congr (quadRamBaseQuotEquivProd F h2 hsplit_n),
    Nat.card_eq_fintype_card, Fintype.card_pi, Nat.cast_prod,
    ← Finset.prod_coe_sort (quadRamSet_finite F d).toFinset]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [← Nat.card_eq_fintype_card]
  have hloc : localQuadRamSubgroup F d 𝔫 v.1 = localRamBaseSubgroup v.1 := by
    simp [localQuadRamSubgroup, (quadRamSet_finite F d).mem_toFinset.mp v.2]
  congr 1; revert hloc; generalize localQuadRamSubgroup F d 𝔫 v.1 = U; rintro rfl; rfl

/-- Unnormalized local `K₁(𝔪)_v / K''_v`-conjugation average at `v`. -/
def localQuadRamConjAvg (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (v : New.FinPlace F)
    (φ : GL (Fin 2) (New.LocField v) → ℂ) (x : GL (Fin 2) (New.LocField v)) : ℂ :=
  ∑ᶠ u : LocalQuadRamQuot F d 𝔫 v, φ (u.out.1 * x * u.out.1⁻¹)

theorem quadRamConjAvg_pureTensorGL2 {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    {𝔫 : (Ideal (𝓞 F))⁰}
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    {S : Finset (New.FinPlace F)} (hRS : (quadRamSet_finite F d).toFinset ⊆ S)
    {f : ∀ v : New.FinPlace F, GL (Fin 2) (New.LocField v) → ℂ}
    (hf : ∀ v ∈ S, IsLocalTestFn (localQuadRamSubgroup F d 𝔫 v) (f v)) :
    quadRamConjAvg F d 𝔫 (pureTensorGL2 (localQuadRamSubgroup F d 𝔫) S f) =
      pureTensorGL2 (localK1 (quadRamModulus F d 𝔫)) S
        (fun v ↦ if v ∈ quadRamSet F d then localQuadRamConjAvg F d 𝔫 v (f v) else f v) := by
  let R := (quadRamSet_finite F d).toFinset
  let _ : Fintype (QuadRamQuot F d 𝔫) := Fintype.ofFinite _
  have hfin_loc (v : R) : Finite (LocalQuadRamQuot F d 𝔫 v.1) :=
    finite_localQuadRamQuot F h2 hsplit_n ((quadRamSet_finite F d).mem_toFinset.mp v.2)
  let _ := fun v : R ↦ Fintype.ofFinite (LocalQuadRamQuot F d 𝔫 v.1)
  ext g
  rw [quadRamConjAvg_eq_sum]
  by_cases hg : ∀ v ∉ S, Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) g ∈
      localK1 (quadRamModulus F d 𝔫) v
  · have hmem_u (u : QuadRamQuot F d 𝔫) :
        ∀ v ∉ S, Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) (u.out.1 * g * u.out.1⁻¹) ∈
          localQuadRamSubgroup F d 𝔫 v := fun v hv ↦ by
      have hv_nram : v ∉ quadRamSet F d := fun hr ↦
        hv (hRS ((quadRamSet_finite F d).mem_toFinset.mpr hr))
      rw [localQuadRamSubgroup_eq_localK1_quadRamModulus_of_not_mem F 𝔫 hv_nram,
        map_mul, map_mul, map_inv]
      have huv := (mem_K1_iff_forall_evalAt _ _).mp u.out.2 v
      exact (localK1 _ v).mul_mem ((localK1 _ v).mul_mem huv (hg v hv)) ((localK1 _ v).inv_mem huv)
    have hterm (u : QuadRamQuot F d 𝔫) :
        pureTensorGL2 (localQuadRamSubgroup F d 𝔫) S f (u.out.1 * g * u.out.1⁻¹) =
          (∏ v ∈ S \ R, f v (Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) g)) *
          ∏ v : R, f v.1 ((quadRamQuotEquivProd F h2 hsplit_n u v).out.1 *
            Matrix.GeneralLinearGroup.map (adeleEvalRingHom v.1) g *
            (quadRamQuotEquivProd F h2 hsplit_n u v).out.1⁻¹) := by
      rw [pureTensorGL2, ite_eq_left_iff.mpr fun h ↦ absurd (hmem_u u) h,
        ← Finset.prod_sdiff hRS, ← Finset.prod_coe_sort R]
      congr 1
      · refine Finset.prod_congr rfl fun v hv ↦ ?_
        have hvS : v ∈ S := (Finset.mem_sdiff.mp hv).1
        have hv_nram : v ∉ quadRamSet F d :=
          (quadRamSet_finite F d).mem_toFinset.not.mp (Finset.mem_sdiff.mp hv).2
        have huv : Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) u.out.1 ∈
            localQuadRamSubgroup F d 𝔫 v := by
          rw [localQuadRamSubgroup_eq_localK1_quadRamModulus_of_not_mem F 𝔫 hv_nram]
          exact (mem_K1_iff_forall_evalAt _ _).mp u.out.2 v
        rw [map_mul, map_mul, map_inv, (hf v hvS).2.1 _ ((localQuadRamSubgroup F d 𝔫 v).inv_mem huv),
          (hf v hvS).1 _ huv]
      · refine Finset.prod_congr rfl fun v _ ↦ ?_
        let a := Matrix.GeneralLinearGroup.map (adeleEvalRingHom v.1) u.out.1
        let b := (quadRamQuotEquivProd F h2 hsplit_n u v).out.1
        have hab : b⁻¹ * a ∈ localQuadRamCore F d 𝔫 v.1 := by
          have hq : QuotientGroup.mk (s := (localQuadRamCore F d 𝔫 v.1).subgroupOf _)
              (⟨a, (mem_K1_iff_forall_evalAt _ _).mp u.out.2 v.1⟩ :
                localK1 (quadRamModulus F d 𝔫) v.1) =
              quadRamQuotEquivProd F h2 hsplit_n u v := by
            conv_rhs => rw [← QuotientGroup.out_eq' u]
            rfl
          have hout : QuotientGroup.mk (s := (localQuadRamCore F d 𝔫 v.1).subgroupOf _)
              (quadRamQuotEquivProd F h2 hsplit_n u v).out =
              QuotientGroup.mk (⟨a, (mem_K1_iff_forall_evalAt _ _).mp u.out.2 v.1⟩ :
                localK1 (quadRamModulus F d 𝔫) v.1) :=
            (QuotientGroup.out_eq' _).trans hq.symm
          have hrel := QuotientGroup.eq.mp hout
          exact hrel
        rw [map_mul, map_mul, map_inv]
        have heq : a * Matrix.GeneralLinearGroup.map (adeleEvalRingHom v.1) g * a⁻¹ =
            (b * (b⁻¹ * a) * b⁻¹) * (b * Matrix.GeneralLinearGroup.map (adeleEvalRingHom v.1) g * b⁻¹) *
            (b * (b⁻¹ * a)⁻¹ * b⁻¹) := by group
        have hc1 : b * (b⁻¹ * a) * b⁻¹ ∈ localQuadRamSubgroup F d 𝔫 v.1 :=
          (localQuadRamCore_conj_mem F h2 hsplit_n v.1 (quadRamQuotEquivProd F h2 hsplit_n u v).out.2 hab).2
        have hc2 : b * (b⁻¹ * a)⁻¹ * b⁻¹ ∈ localQuadRamSubgroup F d 𝔫 v.1 :=
          (localQuadRamCore_conj_mem F h2 hsplit_n v.1 (quadRamQuotEquivProd F h2 hsplit_n u v).out.2
            ((localQuadRamCore F d 𝔫 v.1).inv_mem hab)).2
        rw [heq, (hf v.1 (hRS v.2)).2.1 _ hc2, (hf v.1 (hRS v.2)).1 _ hc1]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Fintype.sum_equiv (quadRamQuotEquivProd F h2 hsplit_n) _
      (fun p ↦ ∏ v : R, f v.1 ((p v).out.1 *
        Matrix.GeneralLinearGroup.map (adeleEvalRingHom v.1) g * (p v).out.1⁻¹)) (fun _ ↦ rfl),
      ← Fintype.prod_sum (fun (v : R) (q : LocalQuadRamQuot F d 𝔫 v.1) ↦
        f v.1 (q.out.1 * Matrix.GeneralLinearGroup.map (adeleEvalRingHom v.1) g * q.out.1⁻¹))]
    rw [pureTensorGL2, ite_eq_left_iff.mpr fun h ↦ absurd hg h,
      ← Finset.prod_sdiff hRS, ← Finset.prod_coe_sort R]
    congr 1
    · refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hv_nram : v ∉ quadRamSet F d :=
        (quadRamSet_finite F d).mem_toFinset.not.mp (Finset.mem_sdiff.mp hv).2
      simp [hv_nram]
    · refine Finset.prod_congr rfl fun v _ ↦ ?_
      have hv_ram : v.1 ∈ quadRamSet F d := (quadRamSet_finite F d).mem_toFinset.mp v.2
      simp only [hv_ram, ↓reduceIte, localQuadRamConjAvg]
      exact (finsum_eq_sum_of_fintype _).symm
  · have hzero (u : QuadRamQuot F d 𝔫) :
        pureTensorGL2 (localQuadRamSubgroup F d 𝔫) S f (u.out.1 * g * u.out.1⁻¹) = 0 := by
      simp only [pureTensorGL2]
      refine ite_eq_right_iff.mpr fun h ↦ absurd (fun v hv ↦ ?_) hg
      have hv_nram : v ∉ quadRamSet F d := fun hr ↦
        hv (hRS ((quadRamSet_finite F d).mem_toFinset.mpr hr))
      have hv1 := h v hv
      rw [localQuadRamSubgroup_eq_localK1_quadRamModulus_of_not_mem F 𝔫 hv_nram,
        map_mul, map_mul, map_inv] at hv1
      have huv := (mem_K1_iff_forall_evalAt _ _).mp u.out.2 v
      have hback := (localK1 _ v).mul_mem ((localK1 _ v).mul_mem ((localK1 _ v).inv_mem huv) hv1) huv
      simpa [mul_assoc] using hback
    rw [Finset.sum_eq_zero fun u _ ↦ hzero u]
    simp only [pureTensorGL2, hg, ↓reduceIte]

lemma quadRamConjAvg_shift_scalar {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    (y : (New.𝔸f F)ˣ) (φ : GL (Fin 2) (New.𝔸f F) → ℂ) (g : GL (Fin 2) (New.𝔸f F)) :
    quadRamConjAvg F d 𝔫 (fun x ↦ φ (scalarGL y * x)) g =
      quadRamConjAvg F d 𝔫 φ (scalarGL y * g) := by
  let _ : Fintype (QuadRamQuot F d 𝔫) := Fintype.ofFinite _
  rw [quadRamConjAvg_eq_sum, quadRamConjAvg_eq_sum]
  refine Finset.sum_congr rfl fun u _ ↦ congrArg φ ?_
  calc scalarGL y * (u.out.1 * g * u.out.1⁻¹)
      = (scalarGL y * u.out.1) * g * u.out.1⁻¹ := by group
    _ = (u.out.1 * scalarGL y) * g * u.out.1⁻¹ := by rw [scalarGL_mul_comm_ops F y u.out.1]
    _ = u.out.1 * (scalarGL y * g) * u.out.1⁻¹ := by group

end LocalCore

end Lib.HilbertGalois
