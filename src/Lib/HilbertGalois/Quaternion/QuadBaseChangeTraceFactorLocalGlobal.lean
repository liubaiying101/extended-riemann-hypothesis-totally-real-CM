module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorClassRel
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorLocalVanish
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceNormAux
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsNorm
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceTestFnWordDefs
public import Lib.HilbertGalois.Quaternion.SubLevelTraceBase
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorBaseFactor
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorLocalMatch
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorPlaces
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorTwistedOrb
import Mathlib.Tactic.Lemma

/-!
# Local-to-global word matching and non-norm vanishing

* `tsum_list_map_eq`: commutes `tsum` with `List.map.sum` under finite supports.
* `isGL2TestFn_shift_scalar`: global left scalar shifts preserve `IsGL2TestFn`.
* `summable_quadTwisted_word_term`: finite double-coset support for word up terms.
* `base_orbital_word_norm_eq_twisted`: matches a single `s_w`-component on norm classes,
  absorbing `2^{qbcWordAddCount L}` uniformly in `L`.
* `base_orbital_word_eq_zero_of_not_norm`: global vanishing when a non-split local norm obstruction exists.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

section LocalGlobalWord

private lemma quadRamK1Avg_shift_scalar {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    (s : (New.𝔸f F)ˣ) (φ : GL (Fin 2) (New.𝔸f F) → ℂ) (x : GL (Fin 2) (New.𝔸f F)) :
    quadRamK1Avg F d 𝔫 (fun g ↦ φ (scalarGL s * g)) x =
      quadRamK1Avg F d 𝔫 φ (scalarGL s * x) := by
  dsimp only [quadRamK1Avg]
  refine congrArg (_ * ·) (tsum_congr fun k ↦ congrArg φ ?_)
  have hcomm (g : GL (Fin 2) (New.𝔸f F)) : scalarGL s * g = g * scalarGL s :=
    Units.ext <| Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
  calc scalarGL s * (k.out.1⁻¹ * x * k.out.1)
      = (scalarGL s * k.out.1⁻¹) * (x * k.out.1) := by group
    _ = (k.out.1⁻¹ * scalarGL s) * (x * k.out.1) := by rw [hcomm]
    _ = k.out.1⁻¹ * (scalarGL s * x) * k.out.1 := by group

private def baseWordLocOrb {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (𝔫 : (Ideal (𝓞 F))⁰) (m : New.FinPlace F → ℕ) (δ : GL (Fin 2) F)
    (s_v : (New.𝔸f F)ˣ) (v : New.FinPlace F) : ℂ :=
  (if v ∈ quadRamSet F d then (ramNormCoeff v)⁻¹ else 1) *
    ∑' q : DoubleCoset.Quotient (Subgroup.centralizer {evalGL v (diagEmb δ)} : Set _) (localK1 𝔫 v : Set _),
      commensIndex (maxCompactSubgroup (Subgroup.centralizer {evalGL v (diagEmb δ)}))
        (Subgroup.centralizer {evalGL v (diagEmb δ)} ⊓ (localK1 𝔫 v).map (MulAut.conj q.out).toMonoidHom) *
        (if v ∈ quadRamSet F d then localKAvg v (localRamBaseSubgroup v) (qbcDownLocFactor F h2 𝔫 m v)
          else qbcDownLocFactor F h2 𝔫 m v)
          (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (adeleEvalRingHom v).toMonoidHom s_v)⁻¹ *
            (q.out⁻¹ * evalGL v (diagEmb δ) * q.out))

private lemma base_word_single_orbital_eq_prod [NumberField.IsTotallyReal F]
    {d ℓ : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid}) (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid})
    {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ)
    (htr : Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F) ≠ 0)
    (s_w : (New.𝔸f (quadExtField F d))ˣ) (S : Finset (New.FinPlace F))
    (hSram : ∀ v ∈ quadRamSet F d, v ∈ S)
    (hSdown : qbcDownPlaces F d g₀.1 L ⊆ S)
    (hSn : ∀ v, v.asIdeal ∣ 𝔫.1 → v ∈ S)
    (hSδ : ∀ v, evalGL v (diagEmb δ) ∉ New.localIntGL (Fin 2) v → v ∈ S)
    (hS2 : ∀ v, Valued.v (2 : New.LocField v) ≠ 1 → v ∈ S)
    (hSΔ : ∀ v, Valued.v ((evalGL v (diagEmb δ)).1.trace ^ 2 -
      4 * ((evalGL v (diagEmb δ)).det : New.LocField v)) ≠ 1 → v ∈ S)
    (hSs : ∀ v, Valued.v ((quadNormIdele F d hσ s_w).1 v) ≠ 1 → v ∈ S) :
    ((quadRamCore F d 𝔫).relIndex (quadRamBaseSubgroup F d 𝔫) : ℂ)⁻¹ *
      ∑' q : Quotient (gl2EllDoubleCosetSetoid (quadRamModulus F d 𝔫) δ),
        (gl2EllStabCard (quadRamModulus F d 𝔫) δ q.out : ℂ)⁻¹ *
          quadRamConjAvg F d 𝔫
            (fun g ↦ pureTensorGL2 (localQuadRamSubgroup F d 𝔫) (qbcDownPlaces F d g₀.1 L)
              (qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L))
              (scalarGL (quadNormIdele F d hσ s_w)⁻¹ * g))
            (q.out⁻¹ * diagEmb δ * q.out) =
      ((gl2CenterUnitsIn (quadRamModulus F d 𝔫)).relIndex (gl2CenterUnitsIn 𝔫) : ℂ)⁻¹ *
        baseTorusVolumeFactor δ 𝔫 *
        ∏ v ∈ S, baseWordLocOrb F h2 𝔫 (qbcDownExp F g₀.1 L) δ (quadNormIdele F d hσ s_w) v := by
  let s_v := quadNormIdele F d hσ s_w
  let f₀ := qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L)
  let hφ : IsGL2TestFn (quadRamBaseSubgroup F d 𝔫)
      (fun g ↦ pureTensorGL2 (localQuadRamSubgroup F d 𝔫) (qbcDownPlaces F d g₀.1 L) f₀
        (scalarGL s_v⁻¹ * g)) :=
    isGL2TestFn_shift_scalar (isGL2TestFn_pureTensorGL2
      (mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n) _
      fun v _ ↦ isLocalTestFn_qbcDownLocFactor F hd.pos hd8 h2 hσ 𝔫 hsplit_n _ v) s_v⁻¹
  rw [ramBase_orbital_eq_K1_quadRamK1Avg F d 𝔫 hδ htr hφ]
  have hpt_eq : pureTensorGL2 (localQuadRamSubgroup F d 𝔫) (qbcDownPlaces F d g₀.1 L) f₀ =
      adelicPureTensor S f₀ :=
    pureTensorGL2_qbcDown_expand_eq_adelic F h2 hsplit_n g₀ L hSdown hSn
  have hcop := not_dvd_quadRamSet_of_hsplit F h2 hsplit_n
  have hRS : (quadRamSet_finite F d).toFinset ⊆ S := fun v hv ↦
    hSram v ((quadRamSet_finite F d).mem_toFinset.mp hv)
  have hloc_ram (v : New.FinPlace F) (hv : v ∈ quadRamSet F d) :
      IsLocalTestFn (localRamBaseSubgroup v) (f₀ v) := by
    have hloc := isLocalTestFn_qbcDownLocFactor F hd.pos hd8 h2 hσ 𝔫 hsplit_n (qbcDownExp F g₀.1 L) v
    have heq : localQuadRamSubgroup F d 𝔫 v = localRamBaseSubgroup v := by simp [localQuadRamSubgroup, hv]
    rwa [heq] at hloc
  have hloc_nram (v : New.FinPlace F) (hv : v ∉ quadRamSet F d) :
      IsLocalTestFn (localK1 𝔫 v) (f₀ v) := by
    have hloc := isLocalTestFn_qbcDownLocFactor F hd.pos hd8 h2 hσ 𝔫 hsplit_n (qbcDownExp F g₀.1 L) v
    have heq : localQuadRamSubgroup F d 𝔫 v = localK1 𝔫 v := by simp [localQuadRamSubgroup, hv]
    rwa [heq] at hloc
  have havg_eq (x : GL (Fin 2) (New.𝔸f F)) :
      quadRamK1Avg F d 𝔫 (fun g ↦ pureTensorGL2 (localQuadRamSubgroup F d 𝔫)
          (qbcDownPlaces F d g₀.1 L) f₀ (scalarGL s_v⁻¹ * g)) x =
        adelicPureTensor S (fun v ↦
          if v ∈ quadRamSet F d then localKAvg v (localRamBaseSubgroup v) (f₀ v) else f₀ v)
          (scalarGL s_v⁻¹ * x) := by
    rw [quadRamK1Avg_shift_scalar, hpt_eq]
    exact quadRamK1Avg_pureTensor F d 𝔫 hcop hRS
      (fun v hv k hk y ↦ ⟨(hloc_ram v hv).1 k hk y, (hloc_ram v hv).2.1 k hk y⟩)
      (fun v _ hv k hk y ↦ ⟨(hloc_nram v hv).1 k hk y, (hloc_nram v hv).2.1 k hk y⟩)
      (scalarGL s_v⁻¹ * x)
  have htsum_avg :
      (∑' q : Quotient (genDoubleCoset (diagEmb (F := F)) (K1 𝔫) (elemCentralizer δ)),
        (genStabCard (diagEmb (F := F)) (K1 𝔫) (gl2CenterUnitsIn 𝔫) (elemCentralizer δ) q.out : ℂ)⁻¹ *
          quadRamK1Avg F d 𝔫 (fun g ↦ pureTensorGL2 (localQuadRamSubgroup F d 𝔫)
              (qbcDownPlaces F d g₀.1 L) f₀ (scalarGL s_v⁻¹ * g)) (q.out⁻¹ * diagEmb δ * q.out)) =
      ∑' q : Quotient (genDoubleCoset (diagEmb (F := F)) (K1 𝔫) (elemCentralizer δ)),
        (genStabCard (diagEmb (F := F)) (K1 𝔫) (gl2CenterUnitsIn 𝔫) (elemCentralizer δ) q.out : ℂ)⁻¹ *
          adelicPureTensor S (fun v ↦
            if v ∈ quadRamSet F d then localKAvg v (localRamBaseSubgroup v) (f₀ v) else f₀ v)
            (scalarGL s_v⁻¹ * (q.out⁻¹ * diagEmb δ * q.out)) :=
    tsum_congr fun q ↦ congrArg (_ * ·) (havg_eq _)
  rw [htsum_avg]
  have hfac := base_orbital_shifted_adelicPureTensor_conj_eq_prod hδ htr 𝔫 S hSn hSδ hS2 hSΔ s_v
    hSs (fun v ↦ if v ∈ quadRamSet F d then localKAvg v (localRamBaseSubgroup v) (f₀ v) else f₀ v)
    (fun v hv ↦ by
      by_cases hram : v ∈ quadRamSet F d
      · rw [ite_eq_left hram, localK1_eq_localIntGL_of_not_dvd_factor 𝔫 (hcop v hram)]
        exact isLocalConjTestFn_localKAvg
          (fun _ hk ↦ localRamBaseSubgroup_le_localIntGL v hk) (hloc_ram v hram)
      · rw [ite_eq_right hram]
        exact isLocalConjTestFn_of_isLocalTestFn (isCompact_localK1_factor 𝔫 v) (hloc_nram v hram))
    (fun v hv ↦ by
      have hnram : v ∉ quadRamSet F d := fun hm ↦ hv (hSram v hm)
      have hv_ndvd : ¬ v.asIdeal ∣ 𝔫.1 := fun hdvd ↦ hv (hSn v hdvd)
      have hv_down : v ∉ qbcDownPlaces F d g₀.1 L := fun hm ↦ hv (hSdown hm)
      have hexp : qbcDownExp F g₀.1 L v = 0 := qbcDownExp_eq_zero_of_not_mem F g₀ L hv_down
      rw [ite_eq_right hnram]
      dsimp only [f₀, qbcDownLocFactor]
      rw [dite_eq_right_iff.mpr fun h ↦ absurd h hnram, hexp]
      by_cases hinert : ∃ w : New.FinPlace (quadExtField F d), w.below F = v ∧ w.q = v.q ^ 2
      · rw [ite_eq_left hinert]; rfl
      · rw [ite_eq_right hinert]
        ext x; simp [localConvPow, localSphericalUnit, localK1_eq_localIntGL_of_not_dvd_factor 𝔫 hv_ndvd])
  rw [hfac, baseFactorTau_eq_baseTorusVolumeFactor]
  have hrel_ram : ((quadRamBaseSubgroup F d 𝔫).relIndex (K1 𝔫) : ℂ) =
      ∏ v ∈ S, if v ∈ quadRamSet F d then (ramNormCoeff v)⁻¹ else 1 := by
    have hmul := ramNormCoeff_prod_mul_relIndex F h2 hsplit_n
    let R := (quadRamSet_finite F d).toFinset
    have hidx : ((quadRamBaseSubgroup F d 𝔫).relIndex (K1 𝔫) : ℂ) = ∏ v ∈ R, (ramNormCoeff v)⁻¹ := by
      rw [Finset.prod_inv_distrib]; exact eq_inv_of_mul_eq_one_left hmul
    rw [hidx, ← Finset.prod_subset hRS (fun v _ hvR ↦ by
      simp [show v ∉ quadRamSet F d from fun hm ↦ hvR ((quadRamSet_finite F d).mem_toFinset.mpr hm)])]
    exact Finset.prod_congr rfl fun v hvR ↦ by
      simp [show v ∈ quadRamSet F d from (quadRamSet_finite F d).mem_toFinset.mp hvR]
  have hprod_split :
      (∏ v ∈ S, baseWordLocOrb F h2 𝔫 (qbcDownExp F g₀.1 L) δ s_v v) =
        (∏ v ∈ S, if v ∈ quadRamSet F d then (ramNormCoeff v)⁻¹ else 1) *
          ∏ v ∈ S, ∑' q : DoubleCoset.Quotient (Subgroup.centralizer {evalGL v (diagEmb δ)} : Set _)
              (localK1 𝔫 v : Set _),
            commensIndex (maxCompactSubgroup (Subgroup.centralizer {evalGL v (diagEmb δ)}))
              (Subgroup.centralizer {evalGL v (diagEmb δ)} ⊓ (localK1 𝔫 v).map (MulAut.conj q.out).toMonoidHom) *
              (if v ∈ quadRamSet F d then localKAvg v (localRamBaseSubgroup v) (f₀ v) else f₀ v)
                (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (adeleEvalRingHom v).toMonoidHom s_v)⁻¹ *
                  (q.out⁻¹ * evalGL v (diagEmb δ) * q.out)) :=
    Finset.prod_mul_distrib
  rw [hrel_ram, div_eq_mul_inv, hprod_split]; ring

theorem base_orbital_word_eq_zero_of_not_norm [NumberField.IsTotallyReal F]
    {d ℓ : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid}) (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid})
    {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ)
    (htr : Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F) ≠ 0)
    (hnot : ∃ (w : New.FinPlace (quadExtField F d))
      (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w),
      ¬ IsLocalTwistedNormAt F d w hwσ δ)
    (s_w : (New.𝔸f (quadExtField F d))ˣ) :
    ∑' q : Quotient (gl2EllDoubleCosetSetoid (quadRamModulus F d 𝔫) δ),
      (gl2EllStabCard (quadRamModulus F d 𝔫) δ q.out : ℂ)⁻¹ *
        quadRamConjAvg F d 𝔫
          (fun g ↦ pureTensorGL2 (localQuadRamSubgroup F d 𝔫) (qbcDownPlaces F d g₀.1 L)
            (qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L))
            (scalarGL (quadNormIdele F d hσ s_w)⁻¹ * g))
          (q.out⁻¹ * diagEmb δ * q.out) = 0 := by
  obtain ⟨w, hwσ, hw_not⟩ := hnot
  obtain ⟨S, hS₀, hSn, hSδ, hS2, hSΔ, hSs⟩ := exists_finset_base_good_places δ hδ 𝔫
    (quadNormIdele F d hσ s_w) ((quadRamSet_finite F d).toFinset ∪ qbcDownPlaces F d g₀.1 L ∪ {w.below F})
  have hSram : ∀ v ∈ quadRamSet F d, v ∈ S := fun v hv ↦
    hS₀ (Finset.mem_union_left _ (Finset.mem_union_left _ ((quadRamSet_finite F d).mem_toFinset.mpr hv)))
  have hSdown : qbcDownPlaces F d g₀.1 L ⊆ S := fun v hv ↦
    hS₀ (Finset.mem_union_left _ (Finset.mem_union_right _ hv))
  have hwS : w.below F ∈ S := hS₀ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hprod := base_word_single_orbital_eq_prod F hd hd8 h2 hσ 𝔫 hsplit_n g₀ L hδ htr s_w S
    hSram hSdown hSn hSδ hS2 hSΔ hSs
  have hvan : baseWordLocOrb F h2 𝔫 (qbcDownExp F g₀.1 L) δ (quadNormIdele F d hσ s_w) (w.below F) = 0 := by
    dsimp only [baseWordLocOrb]
    rw [base_local_word_eq_zero_of_not_isLocalTwistedNormAt F hd hd8 h2 hσ 𝔫 hsplit_n g₀ L hδ w hwσ
      hw_not s_w, mul_zero]
  have hzero : ∏ v ∈ S, baseWordLocOrb F h2 𝔫 (qbcDownExp F g₀.1 L) δ (quadNormIdele F d hσ s_w) v = 0 :=
    Finset.prod_eq_zero hwS hvan
  rw [hzero, mul_zero] at hprod
  have _ : Finite (quadRamBaseSubgroup F d 𝔫 ⧸
      (quadRamCore F d 𝔫).subgroupOf (quadRamBaseSubgroup F d 𝔫)) := finite_quadRamBaseQuot F d 𝔫
  have hne : ((quadRamCore F d 𝔫).relIndex (quadRamBaseSubgroup F d 𝔫) : ℂ)⁻¹ ≠ 0 := by
    rw [Subgroup.relIndex, Subgroup.index_eq_card]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact (mul_eq_zero.mp hprod).resolve_left hne

theorem base_orbital_word_norm_eq_twisted [NumberField.IsTotallyReal F]
    {d ℓ : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (h2 : Module.finrank F (quadExtField F d) = 2)
    [NumberField.IsTotallyReal (quadExtField F d)]
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid}) (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid})
    {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ)
    (htr : Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F) ≠ 0)
    {γ : GL (Fin 2) (quadExtField F d)}
    (hnorm : quadTwistedNormGL2 F d γ = Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ)
    (s_w : (New.𝔸f (quadExtField F d))ˣ) :
    ((quadRamCore F d 𝔫).relIndex (quadRamBaseSubgroup F d 𝔫) : ℂ)⁻¹ *
      ∑' q : Quotient (gl2EllDoubleCosetSetoid (quadRamModulus F d 𝔫) δ),
        (gl2EllStabCard (quadRamModulus F d 𝔫) δ q.out : ℂ)⁻¹ *
          quadRamConjAvg F d 𝔫
            (fun g ↦ pureTensorGL2 (localQuadRamSubgroup F d 𝔫) (qbcDownPlaces F d g₀.1 L)
              (qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L))
              (scalarGL (quadNormIdele F d hσ s_w)⁻¹ * g))
            (q.out⁻¹ * diagEmb δ * q.out) =
      ((gl2CenterUnitsIn (quadRamModulus F d 𝔫)).relIndex (gl2CenterUnitsIn 𝔫) : ℂ)⁻¹ *
        (Nat.card (quadZ0NormOne F d 𝔫 ⧸ (quadZ0Rel F d 𝔫).subgroupOf (quadZ0NormOne F d 𝔫)) : ℂ) *
        ((2 : ℂ) ^ qbcWordAddCount F g₀.1 L)⁻¹ *
        ((qbcWordUpExps F g₀.1 L).map fun n ↦
          ∑' q : Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ),
            (quadTwistedEllStabCard F d 𝔫 γ q.out : ℂ)⁻¹ *
              pureTensorGL2 (localK1 (quadExtLevel F d 𝔫)) (qbcUpPlaces F g₀.1 L)
                (qbcUpLocFactor F d 𝔫 n)
                (scalarGL s_w⁻¹ * (q.out⁻¹ * diagEmb γ * quadSigmaGL2Adele F d q.out))).sum := by
  obtain ⟨S₁, hS1₀, hS1n, hS1δ, hS12, hS1Δ, hS1s⟩ := exists_finset_base_good_places δ hδ 𝔫
    (quadNormIdele F d hσ s_w) ((quadRamSet_finite F d).toFinset ∪ qbcDownPlaces F d g₀.1 L)
  obtain ⟨S₂, hS2up, hS2ram, hS2n, hS2δ, hS22, hS2Δ, hS2γ, hS2s⟩ :=
    exists_finset_twisted_good_places F δ hδ γ 𝔫 s_w (qbcUpPlaces F g₀.1 L)
  let S := S₁ ∪ S₂
  have hSram : ∀ v ∈ quadRamSet F d, v ∈ S := fun v hv ↦ Finset.mem_union_right _ (hS2ram v hv)
  have hSdown : qbcDownPlaces F d g₀.1 L ⊆ S := fun v hv ↦
    Finset.mem_union_left _ (hS1₀ (Finset.mem_union_right _ hv))
  have hprod := base_word_single_orbital_eq_prod F hd hd8 h2 hσ 𝔫 hsplit_n g₀ L hδ htr s_w S
    hSram hSdown (fun v hv ↦ Finset.mem_union_left _ (hS1n v hv))
    (fun v hv ↦ Finset.mem_union_left _ (hS1δ v hv))
    (fun v hv ↦ Finset.mem_union_left _ (hS12 v hv))
    (fun v hv ↦ Finset.mem_union_left _ (hS1Δ v hv))
    (fun v hv ↦ Finset.mem_union_left _ (hS1s v hv))
  have htau : baseTorusVolumeFactor δ 𝔫 = twistedTorusVolumeFactor F d γ 𝔫 := by
    have htr_rat := twisted_tau_ratio_eq F hd h2 hσ hδ hnorm 𝔫
    have hZ_triv : Nat.card (quadCenterFixedInZ0 F d 𝔫 ⧸
        (gl2CenterUnitsIn 𝔫).subgroupOf (quadCenterFixedInZ0 F d 𝔫)) = 1 := by
      rw [quadCenterFixedInZ0_subgroupOf_eq_top]
      exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b ↦ by
        induction a using Quotient.inductionOn' with | h _ =>
        induction b using Quotient.inductionOn' with | h _ => exact QuotientGroup.eq.mpr trivial⟩,
        ⟨QuotientGroup.mk 1⟩⟩
    rwa [hZ_triv, Nat.cast_one, inv_one, one_mul] at htr_rat
  have hUp_sub : qbcUpPlaces F g₀.1 L ⊆ placesAboveFinset F h2 S := fun w hw ↦
    (mem_placesAboveFinset F h2 S w).mpr (Finset.mem_union_right _ (hS2up w hw))
  let cardZ0 : ℂ := Nat.card (quadZ0NormOne F d 𝔫 ⧸ (quadZ0Rel F d 𝔫).subgroupOf (quadZ0NormOne F d 𝔫))
  let twTerm (n : New.FinPlace (quadExtField F d) → ℕ) : ℂ :=
    ∑' q : Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ),
      (quadTwistedEllStabCard F d 𝔫 γ q.out : ℂ)⁻¹ *
        pureTensorGL2 (localK1 (quadExtLevel F d 𝔫)) (qbcUpPlaces F g₀.1 L)
          (qbcUpLocFactor F d 𝔫 n)
          (scalarGL s_w⁻¹ * (q.out⁻¹ * diagEmb γ * quadSigmaGL2Adele F d q.out))
  let baseTerm : ℂ :=
    baseTorusVolumeFactor δ 𝔫 * ∏ v ∈ S, baseWordLocOrb F h2 𝔫 (qbcDownExp F g₀.1 L) δ (quadNormIdele F d hσ s_w) v
  have hrhs_single {n : New.FinPlace (quadExtField F d) → ℕ} (hn : n ∈ qbcWordUpExps F g₀.1 L) :
      cardZ0 * twTerm n = baseTerm := by
    have hpt_up : pureTensorGL2 (localK1 (quadExtLevel F d 𝔫)) (qbcUpPlaces F g₀.1 L)
          (qbcUpLocFactor F d 𝔫 n) =
        pureTensorGL2 (localK1 (quadExtLevel F d 𝔫)) (placesAboveFinset F h2 S)
          (qbcUpLocFactor F d 𝔫 n) :=
      (pureTensorGL2_qbcUpLocFactor_mono F 𝔫 hUp_sub fun w _ hw ↦
        qbcWordUpExps_eq_zero_of_not_mem F g₀ L hn hw).symm
    have htorb := twisted_orbital_shifted_pureTensor_eq_prod F hd hd8 h2 hσ hδ htr hnorm 𝔫 S
      hSram (fun v hv ↦ Finset.mem_union_right _ (hS2n v hv))
      (fun v hv ↦ Finset.mem_union_right _ (hS2δ v hv))
      (fun v hv ↦ Finset.mem_union_right _ (hS22 v hv))
      (fun v hv ↦ Finset.mem_union_right _ (hS2Δ v hv))
      (fun w hw ↦ Finset.mem_union_right _ (hS2γ w hw)) s_w
      (fun w hw ↦ Finset.mem_union_right _ (hS2s w hw))
      (qbcUpLocFactor F d 𝔫 n) fun w _ ↦ isLocalTestFn_qbcUpLocFactor F d 𝔫 n w
    have _ := finite_quadZ0NormOne_quot_rel F d hσ 𝔫
    have hne_z0 : cardZ0 ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hloc_match : baseTerm =
        twistedTorusVolumeFactor F d γ 𝔫 * ∏ v ∈ S,
          twistedLocOrbitalTerm F h2 hσ 𝔫 γ s_w (qbcUpLocFactor F d 𝔫 n) v := by
      dsimp only [baseTerm]; rw [htau]
      exact congrArg (twistedTorusVolumeFactor F d γ 𝔫 * ·) (Finset.prod_congr rfl fun v _ ↦
        (twistedLocOrbitalTerm_word_eq_base F hd hd8 h2 hσ 𝔫 hsplit_n hn hδ hnorm s_w v).symm)
    dsimp only [twTerm]
    rw [hpt_up, htorb, hloc_match, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hne_z0, one_mul]
  have hsum_const := congrArg List.sum
    (List.map_congr_left (f := fun n ↦ cardZ0 * twTerm n) (g := fun _ ↦ baseTerm)
      fun n hn ↦ hrhs_single hn)
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul, qbcWordUpExps_length] at hsum_const
  have hlist_mul : ((qbcWordUpExps F g₀.1 L).map fun n ↦ cardZ0 * twTerm n).sum =
      cardZ0 * ((qbcWordUpExps F g₀.1 L).map twTerm).sum := by
    induction (qbcWordUpExps F g₀.1 L) with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hlist_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum_const
  have h2ne : ((2 : ℂ) ^ qbcWordAddCount F g₀.1 L) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hbase_eq : baseTerm =
      ((2 : ℂ) ^ qbcWordAddCount F g₀.1 L)⁻¹ * (cardZ0 * ((qbcWordUpExps F g₀.1 L).map twTerm).sum) := by
    rw [hsum_const, ← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
  rw [hprod, mul_assoc (((gl2CenterUnitsIn (quadRamModulus F d 𝔫)).relIndex (gl2CenterUnitsIn 𝔫) : ℂ)⁻¹),
    show baseTorusVolumeFactor δ 𝔫 *
        ∏ v ∈ S, baseWordLocOrb F h2 𝔫 (qbcDownExp F g₀.1 L) δ (quadNormIdele F d hσ s_w) v =
      baseTerm from rfl, hbase_eq]
  change _ = _ * cardZ0 * _ * ((qbcWordUpExps F g₀.1 L).map twTerm).sum
  ring

end LocalGlobalWord

end Lib.HilbertGalois
