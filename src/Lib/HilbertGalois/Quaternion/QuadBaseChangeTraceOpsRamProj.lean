module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsRam
import Lib.HilbertGalois.Quaternion.HeckeTestFnBridge
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsConv
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsIdeal
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsLocConv
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsRamLoc
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsRamLocBase
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Lemma

/-!
# Non-split place dichotomy and ramified idempotent projector `ramProjTestFn`

Provides:
* `below_comap_quadExtGalAut`, `eq_of_below_eq_of_ram`, `ramPlaceAbove`,
  `not_dvd_below_of_not_dvd_quadExtLevel`, `ram_or_inert_of_nonSplit`.
* `localRamHeckeTPowAt`, `localRamHeckeTPowAt_eq`, `ramProjLoc`, `ramProjTestFn`,
  `isLocalTestFn_ramProjLoc`, `isGL2TestFn_ramProjTestFn`, `gl2Conv_ramProjTestFn_self`,
  `gl2Conv_ramProjTestFn_comm_ramHeckePow`, `gl2ConvOp_ramProjTestFn_eq_self_of_K1`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

section PlaceDichotomy

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

omit [NumberField F] in
lemma below_comap_quadExtGalAut {d : ℕ} (w : New.FinPlace (quadExtField F d)) :
    (New.FinPlace.comap (quadExtGalAut F d).toRingHom w).below F = w.below F := by
  ext a
  change RingOfIntegers.mapRingHom (quadExtGalAut F d).toRingHom
      (RingOfIntegers.mapRingHom (algebraMap F (quadExtField F d)) a) ∈ w.asIdeal ↔ _
  rw [show RingOfIntegers.mapRingHom (quadExtGalAut F d).toRingHom
      (RingOfIntegers.mapRingHom (algebraMap F (quadExtField F d)) a) =
    RingOfIntegers.mapRingHom (algebraMap F (quadExtField F d)) a from
      Subtype.ext ((quadExtGalAut F d).commutes a)]; rfl

lemma eq_of_below_eq_of_ram {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    {v : New.FinPlace F} (hv : v ∈ quadRamSet F d)
    {w₁ w₂ : New.FinPlace (quadExtField F d)} (h₁ : w₁.below F = v) (h₂ : w₂.below F = v) :
    w₁ = w₂ := by
  obtain ⟨w, hwb, hram⟩ := hv
  have : IsGalois F (quadExtField F d) := isGalois_quadExtField F d
  have hmul := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F) w
  rw [hwb, h2, hram] at hmul
  have hf_pos : 0 < w.asIdeal.inertiaDeg (𝓞 F) := Ideal.inertiaDeg_pos w.asIdeal (𝓞 F)
  have hS1 : {u : New.FinPlace (quadExtField F d) | u.below F = v}.ncard = 1 := by nlinarith
  obtain ⟨u₀, hu₀⟩ := Set.ncard_eq_one.mp hS1
  have hm₁ : w₁ ∈ ({u : New.FinPlace (quadExtField F d) | u.below F = v} : Set _) := h₁
  have hm₂ : w₂ ∈ ({u : New.FinPlace (quadExtField F d) | u.below F = v} : Set _) := h₂
  rw [hu₀] at hm₁ hm₂; exact hm₁.trans hm₂.symm

/-- The unique place of `F₀ = quadExtField F d` lying over a ramified place `v ∈ quadRamSet F d`. -/
def ramPlaceAbove {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    {v : New.FinPlace F} (hv : v ∈ quadRamSet F d) :
    {w : New.FinPlace (quadExtField F d) //
      w.below F = v ∧ w.asIdeal.ramificationIdx (𝓞 F) = 2 ∧
      New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w ∧ w.q = v.q} :=
  let w := hv.choose
  have hwb : w.below F = v := hv.choose_spec.1
  have hram : w.asIdeal.ramificationIdx (𝓞 F) = 2 := hv.choose_spec.2
  have hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w :=
    eq_of_below_eq_of_ram F h2 hv ((below_comap_quadExtGalAut F w).trans hwb) hwb
  have hq : w.q = v.q := by
    have : IsGalois F (quadExtField F d) := isGalois_quadExtField F d
    have hmul := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F) w
    rw [hwb, h2, hram] at hmul
    have hS_pos : 0 < {u : New.FinPlace (quadExtField F d) | u.below F = v}.ncard :=
      (Set.ncard_pos (finite_places_above F h2 v)).mpr ⟨w, hwb⟩
    have hf1 : w.asIdeal.inertiaDeg (𝓞 F) = 1 := by nlinarith
    have : w.asIdeal.LiesOver v.asIdeal := ⟨hwb.symm ▸ rfl⟩
    have hp := Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal
    rw [hf1, pow_one] at hp; exact hp.symm
  ⟨w, hwb, hram, hwσ, hq⟩

lemma not_dvd_below_of_not_dvd_quadExtLevel {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {w : New.FinPlace (quadExtField F d)} (hw : ¬ w.asIdeal ∣ (quadExtLevel F d 𝔫).1) :
    ¬ (w.below F).asIdeal ∣ 𝔫.1 := fun hdvd ↦ hw <| Ideal.dvd_iff_le.mpr <| by
  have hle : 𝔫.1 ≤ (w.below F).asIdeal := Ideal.dvd_iff_le.mp hdvd
  have hmap : Ideal.map (algebraMap (𝓞 F) (𝓞 (quadExtField F d))) 𝔫.1 ≤
      Ideal.map (algebraMap (𝓞 F) (𝓞 (quadExtField F d))) (w.below F).asIdeal := Ideal.map_mono hle
  exact hmap.trans Ideal.map_comap_le

lemma ram_or_inert_of_nonSplit {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w) :
    let v := w.below F
    (w.q = v.q ∧ w.asIdeal.ramificationIdx (𝓞 F) = 2 ∧ v ∈ quadRamSet F d) ∨
    (w.q = v.q ^ 2 ∧ w.q ≠ v.q ∧ w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ v ∉ quadRamSet F d) := by
  intro v
  have : IsGalois F (quadExtField F d) := isGalois_quadExtField F d
  have hgal (τ : quadExtField F d ≃ₐ[F] quadExtField F d) :
      τ = AlgEquiv.refl ∨ τ = quadExtGalAut F d := by
    let pb : PowerBasis F (quadExtField F d) :=
      IntermediateField.adjoin.powerBasis (isIntegral_quadSqrt F d)
    have hgen : IntermediateField.AdjoinSimple.gen F (Rational.realQuadSqrt d) =
        quadExtSqrtMem F d := Subtype.ext rfl
    have hsq : (τ (quadExtSqrtMem F d)) ^ 2 = (quadExtSqrtMem F d) ^ 2 := by
      rw [← map_pow, show (quadExtSqrtMem F d) ^ 2 = algebraMap F (quadExtField F d) (d : F) from
        Subtype.ext (by simpa [quadExtSqrtMem] using Rational.realQuadSqrt_sq d), τ.commutes]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · left; exact AlgEquiv.coe_toAlgHom_injective (pb.algHom_ext (by simpa [pb, hgen] using h))
    · right; exact AlgEquiv.coe_toAlgHom_injective (pb.algHom_ext (by simpa [pb, hgen, hσ] using h))
  have huniq : ∀ u : New.FinPlace (quadExtField F d), u.below F = v → u = w := fun u hu ↦ by
    obtain ⟨τ, hτ⟩ := New.FinPlace.exists_gal_comap_eq (K := F) (L := quadExtField F d) hu.symm
    rcases hgal τ with rfl | rfl
    · exact hτ.symm.trans (HeightOneSpectrum.ext (Ideal.comap_id _))
    · exact hτ.symm.trans hwσ
  have hS1 : {u : New.FinPlace (quadExtField F d) | u.below F = v}.ncard = 1 := by
    rw [show {u : New.FinPlace (quadExtField F d) | u.below F = v} = {w} from
      Set.ext fun u ↦ ⟨fun hu ↦ huniq u hu, fun hu ↦ hu ▸ rfl⟩, Set.ncard_singleton]
  have hmul := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F) w
  rw [h2, show w.below F = v from rfl, hS1, one_mul] at hmul
  have he_pos : 0 < w.asIdeal.ramificationIdx (𝓞 F) := by
    by_contra! h0; have : w.asIdeal.ramificationIdx (𝓞 F) = 0 := by omega
    rw [this, zero_mul] at hmul; omega
  have hf_pos : 0 < w.asIdeal.inertiaDeg (𝓞 F) := Ideal.inertiaDeg_pos w.asIdeal (𝓞 F)
  have he_le : w.asIdeal.ramificationIdx (𝓞 F) ≤ 2 := by nlinarith
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hp := Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal
  interval_cases he : w.asIdeal.ramificationIdx (𝓞 F)
  · right
    have hf2 : w.asIdeal.inertiaDeg (𝓞 F) = 2 := by omega
    rw [hf2] at hp
    have hq_ge : 2 ≤ v.q := by
      have hne1 : Ideal.absNorm v.asIdeal ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr v.isMaximal.ne_top
      have hne0 : Ideal.absNorm v.asIdeal ≠ 0 :=
        mt (fun h0 ↦ Ideal.absNorm_eq_zero_iff.mp h0) v.ne_bot
      change 2 ≤ Ideal.absNorm v.asIdeal; omega
    have hq_eq : w.q = v.q ^ 2 := hp.symm
    refine ⟨hq_eq, by rw [hq_eq]; nlinarith, rfl, fun ⟨w', hw'b, hw'ram⟩ ↦ ?_⟩
    have := huniq w' hw'b; subst this; omega
  · left
    have hf1 : w.asIdeal.inertiaDeg (𝓞 F) = 1 := by omega
    rw [hf1, pow_one] at hp
    exact ⟨hp.symm, rfl, ⟨w, rfl, he⟩⟩

end PlaceDichotomy

section RamProj

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- Local ramified Hecke power indexed directly by a ramified base place `v ∈ quadRamSet F d`. -/
def localRamHeckeTPowAt {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    {v : New.FinPlace F} (hv : v ∈ quadRamSet F d) (n : ℕ) :
    GL (Fin 2) (New.LocField v) → ℂ :=
  (ramPlaceAbove F h2 hv).2.1 ▸
    localRamHeckeTPow F d (ramPlaceAbove F h2 hv).1 (ramPlaceAbove F h2 hv).2.2.2.1 n

private lemma cast_localRamHeckeTPow {d : ℕ} {w₀ w : New.FinPlace (quadExtField F d)}
    (hwσ₀ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w₀ = w₀)
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hwb : w₀.below F = w.below F) (heq : w₀ = w) (n : ℕ) :
    (hwb ▸ localRamHeckeTPow F d w₀ hwσ₀ n : GL (Fin 2) (New.LocField (w.below F)) → ℂ) =
      localRamHeckeTPow F d w hwσ n := by
  subst heq; rfl

lemma localRamHeckeTPowAt_eq {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) (n : ℕ) :
    localRamHeckeTPowAt F h2 (⟨w, rfl, hram⟩ : w.below F ∈ quadRamSet F d) n =
      localRamHeckeTPow F d w hwσ n :=
  cast_localRamHeckeTPow F (ramPlaceAbove F h2 _).2.2.2.1 hwσ (ramPlaceAbove F h2 _).2.1
    (eq_of_below_eq_of_ram F h2 ⟨w, rfl, hram⟩ (ramPlaceAbove F h2 _).2.1 rfl) n

/-- Local factor of the ramified unit projector at `v`. -/
def ramProjLoc {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (v : New.FinPlace F) : GL (Fin 2) (New.LocField v) → ℂ :=
  if hv : v ∈ quadRamSet F d then ramNormCoeff v • localRamHeckeTPowAt F h2 hv 0 else fun _ ↦ 0

/-- Global ramified idempotent projector `∏_{v ∈ R} [K_v : K_ram]⁻¹ · localRamUnitFn_v`. -/
def ramProjTestFn (d : ℕ) (h2 : Module.finrank F (quadExtField F d) = 2) (𝔫 : (Ideal (𝓞 F))⁰) :
    GL (Fin 2) (New.𝔸f F) → ℂ :=
  pureTensorGL2 (localQuadRamSubgroup F d 𝔫) (quadRamSet_finite F d).toFinset (ramProjLoc F h2)

lemma isLocalTestFn_ramProjLoc {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) {v : New.FinPlace F} (hv : v ∈ quadRamSet F d) :
    IsLocalTestFn (localQuadRamSubgroup F d 𝔫 v) (ramProjLoc F h2 v) := by
  obtain ⟨w, rfl, hram, hwσ, -⟩ := ramPlaceAbove F h2 hv
  have hloc : localQuadRamSubgroup F d 𝔫 (w.below F) = localRamBaseSubgroup (w.below F) := by
    simp [localQuadRamSubgroup, hv]
  rw [hloc, ramProjLoc]; simp only [hv, ↓reduceDIte]
  rw [localRamHeckeTPowAt_eq F h2 hwσ hram 0]
  exact isLocalTestFn_smul _ (isLocalTestFn_localRamHeckeTPow hd hd8 hσ w hwσ hram 0)

lemma isGL2TestFn_ramProjTestFn {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂) :
    IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) (ramProjTestFn F d h2 𝔫) :=
  isGL2TestFn_pureTensorGL2 (mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n) _
    fun _ hv ↦ isLocalTestFn_ramProjLoc F hd hd8 h2 hσ 𝔫 ((quadRamSet_finite F d).mem_toFinset.mp hv)

lemma gl2Conv_ramProjTestFn_self {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂) :
    gl2Conv (quadRamBaseSubgroup F d 𝔫) (ramProjTestFn F d h2 𝔫) (ramProjTestFn F d h2 𝔫) =
      ramProjTestFn F d h2 𝔫 := by
  have hloc (v : New.FinPlace F) (hv : v ∈ (quadRamSet_finite F d).toFinset) :=
    isLocalTestFn_ramProjLoc F hd hd8 h2 hσ 𝔫 ((quadRamSet_finite F d).mem_toFinset.mp hv)
  rw [ramProjTestFn, gl2Conv_pureTensorGL2 (mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n)
    _ hloc hloc]
  ext g; simp only [pureTensorGL2]; split_ifs with hg
  · refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hv' : v ∈ quadRamSet F d := (quadRamSet_finite F d).mem_toFinset.mp hv
    obtain ⟨w, rfl, hram, hwσ, -⟩ := ramPlaceAbove F h2 hv'
    have hK : localQuadRamSubgroup F d 𝔫 (w.below F) = localRamBaseSubgroup (w.below F) := by
      simp [localQuadRamSubgroup, hv']
    simp only [ramProjLoc, hv', ↓reduceDIte, localRamHeckeTPowAt_eq F h2 hwσ hram 0, hK]
    change ∑' q : GL (Fin 2) (New.LocField (w.below F)) ⧸ localRamBaseSubgroup (w.below F),
        (ramNormCoeff (w.below F) * localRamUnitFn F d w hwσ q.out) *
          (ramNormCoeff (w.below F) * localRamUnitFn F d w hwσ (q.out⁻¹ * _)) =
      ramNormCoeff (w.below F) * localRamUnitFn F d w hwσ _
    have h1 : ∀ q : GL (Fin 2) (New.LocField (w.below F)) ⧸ localRamBaseSubgroup (w.below F),
        (ramNormCoeff (w.below F) * localRamUnitFn F d w hwσ q.out) *
          (ramNormCoeff (w.below F) * localRamUnitFn F d w hwσ (q.out⁻¹ *
            Matrix.GeneralLinearGroup.map (adeleEvalRingHom (w.below F)) g)) =
        ramNormCoeff (w.below F) * (ramNormCoeff (w.below F) *
          (localRamUnitFn F d w hwσ q.out * localRamUnitFn F d w hwσ (q.out⁻¹ *
            Matrix.GeneralLinearGroup.map (adeleEvalRingHom (w.below F)) g))) := fun _ ↦ by ring
    simp_rw [h1, tsum_mul_left]
    congr 1
    exact congrFun (localConvNorm_localRamUnitFn_self hd hd8 hσ w hwσ hram) _
  · rfl

lemma gl2Conv_ramProjTestFn_comm_ramHeckePow {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) (n : ℕ) :
    gl2Conv (quadRamBaseSubgroup F d 𝔫) (ramProjTestFn F d h2 𝔫) (ramHeckePowTestFn F d 𝔫 w hwσ n) =
      gl2Conv (quadRamBaseSubgroup F d 𝔫) (ramHeckePowTestFn F d 𝔫 w hwσ n) (ramProjTestFn F d h2 𝔫) := by
  let R := (quadRamSet_finite F d).toFinset
  have hv_ram : w.below F ∈ quadRamSet F d := ⟨w, rfl, hram⟩
  have hv_mem : w.below F ∈ R := (quadRamSet_finite F d).mem_toFinset.mpr hv_ram
  have hsub : {w.below F} ⊆ R := Finset.singleton_subset_iff.mpr hv_mem
  let g_w : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u) → ℂ := fun u ↦
    if h : u = w.below F then h ▸ (ramNormCoeff (w.below F) • localRamHeckeTPow F d w hwσ n)
    else fun x ↦ if x ∈ localQuadRamSubgroup F d 𝔫 u then 1 else 0
  have hrw : ramHeckePowTestFn F d 𝔫 w hwσ n = pureTensorGL2 (localQuadRamSubgroup F d 𝔫) R g_w := by
    have h1 : ramHeckePowTestFn F d 𝔫 w hwσ n = pureTensorGL2 (localQuadRamSubgroup F d 𝔫) {w.below F} g_w := by
      ext g; simp only [ramHeckePowTestFn, Pi.smul_apply, smul_eq_mul, pureTensorGL2,
        Finset.prod_singleton, singlePlaceFn_self, g_w, ↓reduceDIte]
      split_ifs <;> simp
    rw [h1]
    exact (pureTensorGL2_mono _ hsub g_w fun u _ hu x ↦ by
      simp [g_w, Finset.mem_singleton.not.mp hu]).symm
  have hgw : ∀ u ∈ R, IsLocalTestFn (localQuadRamSubgroup F d 𝔫 u) (g_w u) := fun u _ ↦ by
    dsimp only [g_w]; split_ifs with hu
    · subst hu
      rw [show localQuadRamSubgroup F d 𝔫 (w.below F) = localRamBaseSubgroup (w.below F) by
        simp [localQuadRamSubgroup, hv_ram]]
      exact isLocalTestFn_smul _ (isLocalTestFn_localRamHeckeTPow hd hd8 hσ w hwσ hram n)
    · exact isLocalTestFn_localUnit u _
  have hrp (u : New.FinPlace F) (hu : u ∈ R) :=
    isLocalTestFn_ramProjLoc F hd hd8 h2 hσ 𝔫 ((quadRamSet_finite F d).mem_toFinset.mp hu)
  rw [hrw, ramProjTestFn,
    gl2Conv_pureTensorGL2 (mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n) R hrp hgw,
    gl2Conv_pureTensorGL2 (mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n) R hgw hrp]
  ext g; simp only [pureTensorGL2]; split_ifs with hg
  · refine Finset.prod_congr rfl fun u hu ↦ ?_
    by_cases heq : u = w.below F
    · subst heq
      have hK : localQuadRamSubgroup F d 𝔫 (w.below F) = localRamBaseSubgroup (w.below F) := by
        simp [localQuadRamSubgroup, hv_ram]
      simp only [ramProjLoc, g_w, hv_ram, ↓reduceDIte, localRamHeckeTPowAt_eq F h2 hwσ hram 0, hK]
      have hL : localConv (w.below F) (localRamBaseSubgroup (w.below F))
            (ramNormCoeff (w.below F) • localRamHeckeTPow F d w hwσ 0)
            (ramNormCoeff (w.below F) • localRamHeckeTPow F d w hwσ n) =
          ramNormCoeff (w.below F) • localConvNorm (w.below F) (localRamBaseSubgroup (w.below F))
            (localRamHeckeTPow F d w hwσ 0) (localRamHeckeTPow F d w hwσ n) := by
        ext x; simp only [localConv, localConvNorm, Pi.smul_apply, smul_eq_mul, ← tsum_mul_left,
          ramNormCoeff]; exact tsum_congr fun _ ↦ by ring
      have hR : localConv (w.below F) (localRamBaseSubgroup (w.below F))
            (ramNormCoeff (w.below F) • localRamHeckeTPow F d w hwσ n)
            (ramNormCoeff (w.below F) • localRamHeckeTPow F d w hwσ 0) =
          ramNormCoeff (w.below F) • localConvNorm (w.below F) (localRamBaseSubgroup (w.below F))
            (localRamHeckeTPow F d w hwσ n) (localRamHeckeTPow F d w hwσ 0) := by
        ext x; simp only [localConv, localConvNorm, Pi.smul_apply, smul_eq_mul, ← tsum_mul_left,
          ramNormCoeff]; exact tsum_congr fun _ ↦ by ring
      rw [hL, hR, localConvNorm_localRamHeckeTPow_comm hd hd8 hσ w hwσ hram 0 n]
    · simp only [g_w, heq, ↓reduceDIte]
      rw [localConv_unit_right (hrp u hu), localConv_unit_left (hrp u hu)]
  · rfl

theorem gl2ConvOp_ramProjTestFn_eq_self_of_K1 [NumberField.IsTotallyReal F] {d : ℕ}
    (hd : 0 < d) (hd8 : d % 8 = 1) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    {f : AdelicFn F} (hf : f ∈ invariantSubmodule (K1 𝔫)) :
    gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (ramProjTestFn F d h2 𝔫) f = f := by
  have hf_ram : f ∈ invariantSubmodule (quadRamBaseSubgroup F d 𝔫) :=
    mem_invariantSubmodule_iff.mpr fun u hu ↦ mem_invariantSubmodule_iff.mp hf u hu.1
  have hind : ∀ S : Finset (New.FinPlace F), S ⊆ (quadRamSet_finite F d).toFinset →
      gl2ConvOp (quadRamBaseSubgroup F d 𝔫)
        (pureTensorGL2 (localQuadRamSubgroup F d 𝔫) S (ramProjLoc F h2)) f = f := fun S ↦ by
    induction S using Finset.induction with
    | empty =>
      intro _
      ext z g
      rw [gl2ConvOp, tsum_eq_single (QuotientGroup.mk 1) fun q hq ↦ ?_]
      · obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (quadRamBaseSubgroup F d 𝔫) 1
        have hk1 : (QuotientGroup.mk (s := quadRamBaseSubgroup F d 𝔫) 1).out ∈
            quadRamBaseSubgroup F d 𝔫 := by rw [hk₀, one_mul]; exact k₀.2
        have hev : pureTensorGL2 (localQuadRamSubgroup F d 𝔫) ∅ (ramProjLoc F h2)
            (QuotientGroup.mk (s := quadRamBaseSubgroup F d 𝔫) 1).out = 1 := by
          simp [pureTensorGL2, (mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n _).mp hk1]
        rw [hev, one_mul, mem_invariantSubmodule_iff.mp hf_ram _ hk1]
      · have hnot : q.out ∉ quadRamBaseSubgroup F d 𝔫 := fun h ↦ hq (by
          rw [← QuotientGroup.out_eq' q]
          exact QuotientGroup.eq.mpr (by simpa using (quadRamBaseSubgroup F d 𝔫).inv_mem h))
        have h0 : pureTensorGL2 (localQuadRamSubgroup F d 𝔫) ∅ (ramProjLoc F h2) q.out = 0 := by
          simp only [pureTensorGL2, Finset.notMem_empty, not_false_eq_true, forall_const,
            Finset.prod_empty]
          exact ite_eq_right_iff.mpr fun h ↦
            absurd ((mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n _).mpr h) hnot
        rw [h0, zero_mul]
    | @insert v S hvS ih =>
      intro hsub
      have hv_ram : v ∈ quadRamSet F d :=
        (quadRamSet_finite F d).mem_toFinset.mp (hsub (Finset.mem_insert_self v S))
      have hS_sub : S ⊆ (quadRamSet_finite F d).toFinset :=
        (Finset.subset_insert v S).trans hsub
      obtain ⟨w, rfl, hram, hwσ, -⟩ := ramPlaceAbove F h2 hv_ram
      have hdisj : Disjoint ({w.below F} : Finset (New.FinPlace F)) S :=
        Finset.disjoint_singleton_left.mpr hvS
      have hfact : pureTensorGL2 (localQuadRamSubgroup F d 𝔫) (insert (w.below F) S) (ramProjLoc F h2) =
          gl2Conv (quadRamBaseSubgroup F d 𝔫) (ramHeckePowTestFn F d 𝔫 w hwσ 0)
            (pureTensorGL2 (localQuadRamSubgroup F d 𝔫) S (ramProjLoc F h2)) := by
        have h1 : ramHeckePowTestFn F d 𝔫 w hwσ 0 =
            pureTensorGL2 (localQuadRamSubgroup F d 𝔫) {w.below F} (ramProjLoc F h2) := by
          ext g
          simp only [ramHeckePowTestFn, Pi.smul_apply, smul_eq_mul, pureTensorGL2,
            Finset.prod_singleton, singlePlaceFn_self, ramProjLoc, hv_ram, ↓reduceDIte,
            localRamHeckeTPowAt_eq F h2 hwσ hram 0]
          split_ifs <;> simp
        rw [h1, gl2Conv_pureTensorGL2_disjoint (mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n)
          hdisj (fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; exact isLocalTestFn_ramProjLoc F hd hd8 h2 hσ 𝔫 hv_ram)
          (fun u hu ↦ isLocalTestFn_ramProjLoc F hd hd8 h2 hσ 𝔫 ((quadRamSet_finite F d).mem_toFinset.mp (hS_sub hu)))]
        ext g; simp only [pureTensorGL2, Finset.singleton_union, ite_self]
      rw [hfact, gl2ConvOp_gl2Conv_eq (isGL2TestFn_ramHeckePowTestFn F hd hd8 h2 hσ 𝔫 hsplit_n w hwσ hram 0)
        (isGL2TestFn_pureTensorGL2 (mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n) S
          fun u hu ↦ isLocalTestFn_ramProjLoc F hd hd8 h2 hσ 𝔫 ((quadRamSet_finite F d).mem_toFinset.mp (hS_sub hu)))
        hf_ram, ih hS_sub, gl2ConvOp_ramUnit_eq_self_of_K1 F hd hd8 h2 hσ 𝔫 hsplit_n w hwσ hram hf]
  exact hind _ Finset.Subset.rfl

end RamProj

end Lib.HilbertGalois
