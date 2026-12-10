module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorBaseFactor
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorLocalWrap
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorNonNorm
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorTwistedOrb
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorTwistedTerms
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceTestFn
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP05
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorBaseTorus
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorPlaces
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorTwistedOrbTerms
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Local orbital matching and non-norm vanishing for base-change words

* `baseFactorTau_eq_baseTorusVolumeFactor`: bridge `baseFactorTau = baseTorusVolumeFactor`.
* `pureTensorGL2_qbcDown_expand_eq_adelic`: expand `qbcDownPlaces` to a good `S` and convert to `adelicPureTensor`.
* `ramNormCoeff_prod_mul_relIndex`: exact cancellation `[K₁(𝔫) : K_ram] * ∏_{v ∈ R} ramNormCoeff v = 1`.
* `twistedLocOrbitalTerm_word_eq_base`: per-place matching at `v ∈ S` for every `n ∈ qbcWordUpExps`.
* `base_local_word_eq_zero_of_not_isLocalTwistedNormAt`: local vanishing when `¬ IsLocalTwistedNormAt`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

omit [NumberField F] in
private lemma qbcGenExpDown_eq_zero_of_ne {d ℓ : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (g : QBCGen F d ℓ 𝔫) {v : New.FinPlace F} (hv : v ≠ qbcGenBasePlace F g) :
    qbcGenExpDown F g v = 0 := by
  cases g with
  | splitTAdd u _ _ _ | splitTMul u _ _ _ | splitUAdd u _ _ _ | splitUMul u _ _ _ =>
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hv
  | nonSplitT w _ => exact ite_eq_right_iff.mpr fun h ↦ absurd h hv

lemma qbcDownExp_eq_zero_of_not_mem {d ℓ : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid}) (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid})
    {v : New.FinPlace F} (hv : v ∉ qbcDownPlaces F d g₀.1 L) :
    qbcDownExp F g₀.1 L v = 0 := by
  simp only [qbcDownPlaces, Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_map,
    not_or, not_exists, not_and] at hv
  have h0 : qbcGenExpDown F g₀.1 v = 0 := qbcGenExpDown_eq_zero_of_ne F g₀.1 hv.2.1
  have hL : (L.map fun g ↦ qbcGenExpDown F g.1 v).sum = 0 :=
    List.sum_eq_zero fun x hx ↦ by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      exact qbcGenExpDown_eq_zero_of_ne F g.1 fun h ↦ hv.2.2 g hg h.symm
  change qbcGenExpDown F g₀.1 v + (L.map fun g ↦ qbcGenExpDown F g.1 v).sum = 0
  rw [h0, hL, add_zero]

omit [NumberField F] in
private lemma mem_qbcGenUpExps_eq_zero_of_not_mem {d ℓ : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {g : QBCGen F d ℓ 𝔫} {n : New.FinPlace (quadExtField F d) → ℕ}
    (hn : n ∈ qbcGenUpExps F g) {w : New.FinPlace (quadExtField F d)} (hw : w ∉ qbcGenUpPlaces F g) :
    n w = 0 := by
  cases g <;> simp only [qbcGenUpExps, qbcGenUpPlaces, List.mem_cons, List.not_mem_nil, or_false,
    Finset.mem_insert, Finset.mem_singleton, not_or] at hn hw
  all_goals rcases hn with rfl | hn <;> simp_all

private lemma mem_addExpLists_iff {α : Type*} {xs ys : List (α → ℕ)} {n : α → ℕ} :
    n ∈ addExpLists xs ys ↔ ∃ a ∈ xs, ∃ b ∈ ys, n = fun u ↦ a u + b u := by
  induction xs with
  | nil => simp [addExpLists]
  | cons x rest ih =>
    simp only [addExpLists, List.flatMap_cons, List.mem_append, List.mem_map, List.mem_cons]
    constructor
    · rintro (⟨b, hb, rfl⟩ | h)
      · exact ⟨x, Or.inl rfl, b, hb, rfl⟩
      · obtain ⟨a, ha, b, hb, rfl⟩ := ih.mp h; exact ⟨a, Or.inr ha, b, hb, rfl⟩
    · rintro ⟨a, rfl | ha, b, hb, rfl⟩
      · exact Or.inl ⟨b, hb, rfl⟩
      · exact Or.inr (ih.mpr ⟨a, ha, b, hb, rfl⟩)

lemma qbcWordUpExps_eq_zero_of_not_mem {d ℓ : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid}) (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid})
    {n : New.FinPlace (quadExtField F d) → ℕ} (hn : n ∈ qbcWordUpExps F g₀.1 L)
    {w : New.FinPlace (quadExtField F d)} (hw : w ∉ qbcUpPlaces F g₀.1 L) :
    n w = 0 := by
  have hlist : ∀ (M : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}) {m},
      m ∈ qbcListUpExps F M → w ∉ (M.map fun g ↦ qbcGenUpPlaces F g.1).foldr (· ∪ ·) ∅ →
      m w = 0 := by
    intro M; induction M with
    | nil =>
      intro m hm _; simp only [qbcListUpExps, List.mem_singleton] at hm; subst hm; rfl
    | cons hd tl ih =>
      intro m hm hwM
      simp only [qbcListUpExps, List.map_cons, List.foldr_cons, Finset.mem_union, not_or] at hm hwM
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_addExpLists_iff.mp hm
      simp [mem_qbcGenUpExps_eq_zero_of_not_mem F ha hwM.1, ih hb hwM.2]
  simp only [qbcUpPlaces, Finset.mem_union, not_or] at hw
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_addExpLists_iff.mp hn
  simp [mem_qbcGenUpExps_eq_zero_of_not_mem F ha hw.1, hlist L hb hw.2]

lemma pureTensorGL2_qbcDown_expand_eq_adelic {d ℓ : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    {𝔫 : (Ideal (𝓞 F))⁰}
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid}) (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid})
    {S : Finset (New.FinPlace F)} (hDS : qbcDownPlaces F d g₀.1 L ⊆ S)
    (h𝔫S : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 → v ∈ S) :
    pureTensorGL2 (localQuadRamSubgroup F d 𝔫) (qbcDownPlaces F d g₀.1 L)
        (qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L)) =
      adelicPureTensor S (qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L)) := by
  have hRS : (quadRamSet_finite F d).toFinset ⊆ S :=
    Finset.Subset.trans Finset.subset_union_left hDS
  rw [← pureTensorGL2_mono (localQuadRamSubgroup F d 𝔫) hDS
      (qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L)) fun v _ hv x ↦ by
    have hnram : v ∉ quadRamSet F d := fun hm ↦
      hv (Finset.mem_union_left _ ((quadRamSet_finite F d).mem_toFinset.mpr hm))
    have hexp : qbcDownExp F g₀.1 L v = 0 := qbcDownExp_eq_zero_of_not_mem F g₀ L hv
    dsimp only [qbcDownLocFactor]; rw [dite_eq_right_iff.mpr fun h ↦ absurd h hnram, hexp]
    by_cases hinert : ∃ w : New.FinPlace (quadExtField F d), w.below F = v ∧ w.q = v.q ^ 2
    · obtain ⟨w, hwb, hq⟩ := hinert
      have hloc : localQuadRamSubgroup F d 𝔫 v = New.localIntGL (Fin 2) v := by
        simp [localQuadRamSubgroup, hnram,
          localK1_eq_localIntGL_of_not_dvd 𝔫 (not_dvd_of_inert F h2 hsplit_n hwb hq)]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨w, hwb, hq⟩ h, localConvPow, ← hloc]
    · have hloc : localQuadRamSubgroup F d 𝔫 v = localK1 𝔫 v := by simp [localQuadRamSubgroup, hnram]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hinert, localConvPow, ← hloc]]
  exact pureTensorGL2_localQuadRam_eq_adelicPureTensor F 𝔫 hRS h𝔫S _

omit [Algebra F New.Ω] in
lemma localKAvg_shift_scalar {v : New.FinPlace F} (U : Subgroup (GL (Fin 2) (New.LocField v)))
    (φ : GL (Fin 2) (New.LocField v) → ℂ) (c : (New.LocField v)ˣ) (g : GL (Fin 2) (New.LocField v)) :
    localKAvg v U (fun x ↦ φ (Matrix.GeneralLinearGroup.scalar (Fin 2) c * x)) g =
      localKAvg v U φ (Matrix.GeneralLinearGroup.scalar (Fin 2) c * g) := by
  dsimp only [localKAvg]; congr 1; refine tsum_congr fun k ↦ ?_; congr 1
  have hsc : Matrix.GeneralLinearGroup.scalar (Fin 2) c * k.out.1⁻¹ =
      k.out.1⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) c := Units.ext (Matrix.ext fun i j ↦ by
    simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm])
  calc Matrix.GeneralLinearGroup.scalar (Fin 2) c * (k.out.1⁻¹ * g * k.out.1)
      = (Matrix.GeneralLinearGroup.scalar (Fin 2) c * k.out.1⁻¹) * g * k.out.1 := by group
    _ = k.out.1⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) c * g) * k.out.1 := by rw [hsc]; group

private lemma twistedLocOrbitalTerm_word_eq_split [NumberField.IsTotallyReal F]
    {d ℓ : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) {g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid}} {L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}}
    {n : New.FinPlace (quadExtField F d) → ℕ} (hn : n ∈ qbcWordUpExps F g₀.1 L)
    {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ)
    {γ : GL (Fin 2) (quadExtField F d)}
    (hnorm : quadTwistedNormGL2 F d γ = Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ)
    (s_w : (New.𝔸f (quadExtField F d))ˣ) {v : New.FinPlace F} (hsp : isSplitPlace F (d := d) v) :
    twistedLocOrbitalTerm F h2 hσ 𝔫 γ s_w (qbcUpLocFactor F d 𝔫 n) v =
      ∑' q : DoubleCoset.Quotient (Subgroup.centralizer {evalGL v (diagEmb δ)} : Set _) (localK1 𝔫 v : Set _),
        commensIndex (maxCompactSubgroup (Subgroup.centralizer {evalGL v (diagEmb δ)}))
          (Subgroup.centralizer {evalGL v (diagEmb δ)} ⊓ (localK1 𝔫 v).map (MulAut.conj q.out).toMonoidHom) *
          qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L) v
            (Matrix.GeneralLinearGroup.scalar (Fin 2)
                (Units.map (adeleEvalRingHom v).toMonoidHom (quadNormIdele F d hσ s_w))⁻¹ *
              (q.out⁻¹ * evalGL v (diagEmb δ) * q.out)) := by
  let w₁ := hsp.choose; let w₂ := hsp.choose_spec.choose; let hs := hsp.choose_spec.choose_spec
  let E₁ := splitLocGLEquivAt F hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1
  let E₂ := splitLocGLEquivAt F hs.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1
  let γ₁ := E₁.symm (evalGL w₁ (diagEmb γ)); let γ₂ := E₂.symm (evalGL w₂ (diagEmb γ))
  let z₁ := Units.map (splitLocRingEquivAt F hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1).symm.toRingHom.toMonoidHom
    (Units.map (adeleEvalRingHom w₁).toMonoidHom s_w)
  let z₂ := Units.map (splitLocRingEquivAt F hs.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1).symm.toRingHom.toMonoidHom
    (Units.map (adeleEvalRingHom w₂).toMonoidHom s_w)
  have hprod : γ₁ * γ₂ = evalGL v (diagEmb δ) :=
    split_norm_rel F hs.2.1 hs.2.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1
      hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.1 hnorm
  have hz : z₁ * z₂ = Units.map (adeleEvalRingHom v).toMonoidHom (quadNormIdele F d hσ s_w) :=
    Units.ext (quadNormIdele_eval_split F hσ hs.2.1 hs.2.2.1 hs.2.2.2.1
      hs.2.2.2.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1 s_w).symm
  rw [twistedLocOrbitalTerm_eq_split F h2 hσ 𝔫 γ s_w (qbcUpLocFactor F d 𝔫 n) hs.1 hs.2.1 hs.2.2.1
      hs.2.2.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1
      (isLocalTestFn_qbcUpLocFactor F d 𝔫 n w₁) (isLocalTestFn_qbcUpLocFactor F d 𝔫 n w₂)]
  have hmatch := local_twisted_orbital_split_word F h2 hσ 𝔫 hn hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
    hs.2.2.2.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1 z₁ z₂ γ₁ γ₂
    (by rw [hprod]; exact (reg_of_isTotallyImaginaryElliptic hδ).2 v)
  change _ = _; rw [← hprod, ← hz]; exact hmatch

lemma tsum_doubleCoset_congr_K {G : Type*} [Group G] (H : Subgroup G) {K₁ K₂ : Subgroup G}
    (hK : K₁ = K₂) (F : Subgroup G → G → ℂ) :
    (∑' q : DoubleCoset.Quotient (H : Set G) (K₁ : Set G), F K₁ q.out) =
      ∑' q : DoubleCoset.Quotient (H : Set G) (K₂ : Set G), F K₂ q.out := by
  subst hK; rfl

lemma tsum_doubleCoset_congr_H {G : Type*} [Group G] {H₁ H₂ : Subgroup G}
    (hH : H₁ = H₂) (K : Subgroup G) (F : Subgroup G → G → ℂ) :
    (∑' q : DoubleCoset.Quotient (H₁ : Set G) (K : Set G), F H₁ q.out) =
      ∑' q : DoubleCoset.Quotient (H₂ : Set G) (K : Set G), F H₂ q.out := by
  subst hH; rfl

private lemma twistedLocOrbitalTerm_word_eq_nonsplit [NumberField.IsTotallyReal F]
    {d ℓ : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    {g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid}} {L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}}
    {n : New.FinPlace (quadExtField F d) → ℕ} (hn : n ∈ qbcWordUpExps F g₀.1 L)
    {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ)
    {γ : GL (Fin 2) (quadExtField F d)}
    (hnorm : quadTwistedNormGL2 F d γ = Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ)
    (s_w : (New.𝔸f (quadExtField F d))ˣ) {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w) :
    let v := w.below F
    twistedLocOrbitalTerm F h2 hσ 𝔫 γ s_w (qbcUpLocFactor F d 𝔫 n) v =
      (if v ∈ quadRamSet F d then (ramNormCoeff v)⁻¹ else 1) *
        ∑' q : DoubleCoset.Quotient (Subgroup.centralizer {evalGL v (diagEmb δ)} : Set _) (localK1 𝔫 v : Set _),
          commensIndex (maxCompactSubgroup (Subgroup.centralizer {evalGL v (diagEmb δ)}))
            (Subgroup.centralizer {evalGL v (diagEmb δ)} ⊓ (localK1 𝔫 v).map (MulAut.conj q.out).toMonoidHom) *
            (if v ∈ quadRamSet F d then localKAvg v (localRamBaseSubgroup v) (qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L) v)
              else qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L) v)
              (Matrix.GeneralLinearGroup.scalar (Fin 2)
                  (Units.map (adeleEvalRingHom v).toMonoidHom (quadNormIdele F d hσ s_w))⁻¹ *
                (q.out⁻¹ * evalGL v (diagEmb δ) * q.out)) := by
  intro v
  have hw_ndvd : ¬ w.asIdeal ∣ (quadExtLevel F d 𝔫).1 :=
    not_dvd_quadExtLevel_of_nonSplit F h2 hσ hsplit_n hwσ
  have hv_ndvd : ¬ v.asIdeal ∣ 𝔫.1 := fun hdvd ↦ by
    obtain ⟨w₁, w₂, hne, hb₁, hb₂, hw₁₂⟩ := hsplit_n v hdvd
    exact not_split_and_nonSplit F h2 hσ hne hb₁ hb₂ hw₁₂ rfl hwσ
  have hKw : localK1 (quadExtLevel F d 𝔫) w = New.localIntGL (Fin 2) w :=
    localK1_eq_localIntGL_of_not_dvd_factor _ hw_ndvd
  have hKv : localK1 𝔫 v = New.localIntGL (Fin 2) v :=
    localK1_eq_localIntGL_of_not_dvd_factor 𝔫 hv_ndvd
  let z_w : (New.LocField w)ˣ := Units.map (adeleEvalRingHom w).toMonoidHom s_w
  have hsv : localNormAt F hd h2 hσ w hwσ z_w =
      Units.map (adeleEvalRingHom v).toMonoidHom (quadNormIdele F d hσ s_w) :=
    Units.ext (quadNormIdele_eval_nonsplit F hd h2 hσ hwσ s_w).symm
  rw [twistedLocOrbitalTerm_eq_nonsplit F h2 hσ 𝔫 γ s_w (qbcUpLocFactor F d 𝔫 n) rfl hwσ]
  dsimp only [nonSplitLocTwistedOrbitalTerm]
  have hnorm_w := nonsplit_norm_rel F hwσ hnorm
  have hlhs_rewrite :
      (∑' q : DoubleCoset.Quotient (nonSplitTwistedZ F hwσ (evalGL w (diagEmb γ)) : Set _)
          (localK1 (quadExtLevel F d 𝔫) w : Set _),
        commensIndex (maxCompactSubgroup (nonSplitTwistedZ F hwσ (evalGL w (diagEmb γ))))
          (nonSplitTwistedZ F hwσ (evalGL w (diagEmb γ)) ⊓
            (localK1 (quadExtLevel F d 𝔫) w).map (MulAut.conj q.out).toMonoidHom) *
          qbcUpLocFactor F d 𝔫 n w (Matrix.GeneralLinearGroup.scalar (Fin 2) z_w⁻¹ *
            (q.out⁻¹ * evalGL w (diagEmb γ) *
              Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) q.out))) =
      ∑' q : DoubleCoset.Quotient (nonSplitTwistedZ F hwσ (evalGL w (diagEmb γ)) : Set _)
          (New.localIntGL (Fin 2) w : Set _),
        commensIndex (maxCompactSubgroup (nonSplitTwistedZ F hwσ (evalGL w (diagEmb γ))))
          (nonSplitTwistedZ F hwσ (evalGL w (diagEmb γ)) ⊓
            (New.localIntGL (Fin 2) w).map (MulAut.conj q.out).toMonoidHom) *
          qbcUpLocFactor F d 𝔫 n w (Matrix.GeneralLinearGroup.scalar (Fin 2) z_w⁻¹ *
            (q.out⁻¹ * evalGL w (diagEmb γ) *
              Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) q.out)) :=
    tsum_doubleCoset_congr_K (nonSplitTwistedZ F hwσ (evalGL w (diagEmb γ))) hKw fun K x ↦
      commensIndex (maxCompactSubgroup (nonSplitTwistedZ F hwσ (evalGL w (diagEmb γ))))
        (nonSplitTwistedZ F hwσ (evalGL w (diagEmb γ)) ⊓ K.map (MulAut.conj x).toMonoidHom) *
        qbcUpLocFactor F d 𝔫 n w (Matrix.GeneralLinearGroup.scalar (Fin 2) z_w⁻¹ *
          (x⁻¹ * evalGL w (diagEmb γ) *
            Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) x))
  refine hlhs_rewrite.trans ?_
  rcases ram_or_inert_of_nonSplit F h2 hσ hwσ with ⟨_, hram, hv_ram⟩ | ⟨hinert, _, _, hnram⟩
  · change v ∈ quadRamSet F d at hv_ram
    rw [ite_eq_left hv_ram, ite_eq_left hv_ram]
    have hmatch := local_twisted_orbital_ram_word F hd hd8 h2 hσ 𝔫 hn w hwσ hw_ndvd hram
      (evalGL w (diagEmb γ)) (evalGL v (diagEmb δ))
      ((reg_of_isTotallyImaginaryElliptic hδ).2 v) hnorm_w z_w
    have hsmul (x : GL (Fin 2) (New.LocField v)) :
        qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L) v x =
          ramNormCoeff v • localRamHeckeTPowAt F h2 hv_ram (qbcDownExp F g₀.1 L v) x := by
      dsimp only [qbcDownLocFactor]; rw [dite_eq_left_of_eq_true (eq_true hv_ram)]; rfl
    have hKAvg_smul (x : GL (Fin 2) (New.LocField v)) :
        localKAvg v (localRamBaseSubgroup v) (qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L) v) x =
          ramNormCoeff v * localKAvg v (localRamBaseSubgroup v)
            (localRamHeckeTPowAt F h2 hv_ram (qbcDownExp F g₀.1 L v)) x := by
      simp only [localKAvg, hsmul, smul_eq_mul, tsum_mul_left]; ring
    have hmatch' :
        (∑' q : DoubleCoset.Quotient (nonSplitTwistedZ F hwσ (evalGL w (diagEmb γ)) : Set _)
            (New.localIntGL (Fin 2) w : Set _),
          commensIndex (maxCompactSubgroup (nonSplitTwistedZ F hwσ (evalGL w (diagEmb γ))))
            (nonSplitTwistedZ F hwσ (evalGL w (diagEmb γ)) ⊓
              (New.localIntGL (Fin 2) w).map (MulAut.conj q.out).toMonoidHom) *
            qbcUpLocFactor F d 𝔫 n w (Matrix.GeneralLinearGroup.scalar (Fin 2) z_w⁻¹ *
              (q.out⁻¹ * evalGL w (diagEmb γ) *
                Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) q.out))) =
        ∑' q : DoubleCoset.Quotient (Subgroup.centralizer {evalGL v (diagEmb δ)} : Set _)
            (New.localIntGL (Fin 2) v : Set _),
          commensIndex (maxCompactSubgroup (Subgroup.centralizer {evalGL v (diagEmb δ)}))
            (Subgroup.centralizer {evalGL v (diagEmb δ)} ⊓
              (New.localIntGL (Fin 2) v).map (MulAut.conj q.out).toMonoidHom) *
            localKAvg v (localRamBaseSubgroup v)
              (fun g ↦ localRamHeckeTPowAt F h2 hv_ram (qbcDownExp F g₀.1 L v)
                (Matrix.GeneralLinearGroup.scalar (Fin 2) (localNormAt F hd h2 hσ w hwσ z_w)⁻¹ * g))
              (q.out⁻¹ * evalGL v (diagEmb δ) * q.out) := hmatch
    have hne : ramNormCoeff v ≠ 0 := by
      dsimp only [ramNormCoeff]
      exact inv_ne_zero (Nat.cast_ne_zero.mpr (by
        rw [QBCR.card_localIntGL_quot_ramBase hd8 w hram]; positivity))
    have hpull_mul :
        (∑' q : DoubleCoset.Quotient (Subgroup.centralizer {evalGL v (diagEmb δ)} : Set _)
            (New.localIntGL (Fin 2) v : Set _),
          commensIndex (maxCompactSubgroup (Subgroup.centralizer {evalGL v (diagEmb δ)}))
            (Subgroup.centralizer {evalGL v (diagEmb δ)} ⊓
              (New.localIntGL (Fin 2) v).map (MulAut.conj q.out).toMonoidHom) *
            localKAvg v (localRamBaseSubgroup v) (qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L) v)
              (Matrix.GeneralLinearGroup.scalar (Fin 2)
                  (Units.map (adeleEvalRingHom v).toMonoidHom (quadNormIdele F d hσ s_w))⁻¹ *
                (q.out⁻¹ * evalGL v (diagEmb δ) * q.out))) =
        ramNormCoeff v * ∑' q : DoubleCoset.Quotient (Subgroup.centralizer {evalGL v (diagEmb δ)} : Set _)
            (New.localIntGL (Fin 2) v : Set _),
          commensIndex (maxCompactSubgroup (Subgroup.centralizer {evalGL v (diagEmb δ)}))
            (Subgroup.centralizer {evalGL v (diagEmb δ)} ⊓
              (New.localIntGL (Fin 2) v).map (MulAut.conj q.out).toMonoidHom) *
            localKAvg v (localRamBaseSubgroup v)
              (fun g ↦ localRamHeckeTPowAt F h2 hv_ram (qbcDownExp F g₀.1 L v)
                (Matrix.GeneralLinearGroup.scalar (Fin 2) (localNormAt F hd h2 hσ w hwσ z_w)⁻¹ * g))
              (q.out⁻¹ * evalGL v (diagEmb δ) * q.out) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun q ↦ ?_
      rw [hKAvg_smul, localKAvg_shift_scalar, hsv]; ring
    have hk_rhs := tsum_doubleCoset_congr_K (Subgroup.centralizer {evalGL v (diagEmb δ)}) hKv.symm fun K x ↦
      commensIndex (maxCompactSubgroup (Subgroup.centralizer {evalGL v (diagEmb δ)}))
        (Subgroup.centralizer {evalGL v (diagEmb δ)} ⊓ K.map (MulAut.conj x).toMonoidHom) *
        localKAvg v (localRamBaseSubgroup v) (qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L) v)
          (Matrix.GeneralLinearGroup.scalar (Fin 2)
              (Units.map (adeleEvalRingHom v).toMonoidHom (quadNormIdele F d hσ s_w))⁻¹ *
            (x⁻¹ * evalGL v (diagEmb δ) * x))
    refine hmatch'.trans (Eq.trans ?_ (congrArg ((ramNormCoeff v)⁻¹ * ·) (hk_rhs.symm.trans hpull_mul)).symm)
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  · change v ∉ quadRamSet F d at hnram
    rw [ite_eq_right hnram, ite_eq_right hnram, one_mul]
    have hmatch := local_twisted_orbital_inert_word F hd hd8 h2 hσ 𝔫 hn w hwσ hw_ndvd hinert
      (evalGL w (diagEmb γ)) (evalGL v (diagEmb δ))
      ((reg_of_isTotallyImaginaryElliptic hδ).2 v) hnorm_w z_w
    have hmatch' :
        (∑' q : DoubleCoset.Quotient (nonSplitTwistedZ F hwσ (evalGL w (diagEmb γ)) : Set _)
            (New.localIntGL (Fin 2) w : Set _),
          commensIndex (maxCompactSubgroup (nonSplitTwistedZ F hwσ (evalGL w (diagEmb γ))))
            (nonSplitTwistedZ F hwσ (evalGL w (diagEmb γ)) ⊓
              (New.localIntGL (Fin 2) w).map (MulAut.conj q.out).toMonoidHom) *
            qbcUpLocFactor F d 𝔫 n w (Matrix.GeneralLinearGroup.scalar (Fin 2) z_w⁻¹ *
              (q.out⁻¹ * evalGL w (diagEmb γ) *
                Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) q.out))) =
        ∑' q : DoubleCoset.Quotient (Subgroup.centralizer {evalGL v (diagEmb δ)} : Set _)
            (New.localIntGL (Fin 2) v : Set _),
          commensIndex (maxCompactSubgroup (Subgroup.centralizer {evalGL v (diagEmb δ)}))
            (Subgroup.centralizer {evalGL v (diagEmb δ)} ⊓
              (New.localIntGL (Fin 2) v).map (MulAut.conj q.out).toMonoidHom) *
            qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L) v
              (Matrix.GeneralLinearGroup.scalar (Fin 2) (localNormAt F hd h2 hσ w hwσ z_w)⁻¹ *
                (q.out⁻¹ * evalGL v (diagEmb δ) * q.out)) := hmatch
    refine hmatch'.trans ?_
    refine Eq.trans ?_
      (tsum_doubleCoset_congr_K (Subgroup.centralizer {evalGL v (diagEmb δ)}) hKv.symm fun K x ↦
        commensIndex (maxCompactSubgroup (Subgroup.centralizer {evalGL v (diagEmb δ)}))
          (Subgroup.centralizer {evalGL v (diagEmb δ)} ⊓ K.map (MulAut.conj x).toMonoidHom) *
          qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L) v
            (Matrix.GeneralLinearGroup.scalar (Fin 2)
                (Units.map (adeleEvalRingHom v).toMonoidHom (quadNormIdele F d hσ s_w))⁻¹ *
              (x⁻¹ * evalGL v (diagEmb δ) * x)))
    simp only [hsv]

lemma twistedLocOrbitalTerm_word_eq_base [NumberField.IsTotallyReal F]
    {d ℓ : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    {g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid}} {L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}}
    {n : New.FinPlace (quadExtField F d) → ℕ} (hn : n ∈ qbcWordUpExps F g₀.1 L)
    {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ)
    {γ : GL (Fin 2) (quadExtField F d)}
    (hnorm : quadTwistedNormGL2 F d γ = Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ)
    (s_w : (New.𝔸f (quadExtField F d))ˣ) (v : New.FinPlace F) :
    twistedLocOrbitalTerm F h2 hσ 𝔫 γ s_w (qbcUpLocFactor F d 𝔫 n) v =
      (if v ∈ quadRamSet F d then (ramNormCoeff v)⁻¹ else 1) *
        ∑' q : DoubleCoset.Quotient (Subgroup.centralizer {evalGL v (diagEmb δ)} : Set _) (localK1 𝔫 v : Set _),
          commensIndex (maxCompactSubgroup (Subgroup.centralizer {evalGL v (diagEmb δ)}))
            (Subgroup.centralizer {evalGL v (diagEmb δ)} ⊓ (localK1 𝔫 v).map (MulAut.conj q.out).toMonoidHom) *
            (if v ∈ quadRamSet F d then localKAvg v (localRamBaseSubgroup v) (qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L) v)
              else qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L) v)
              (Matrix.GeneralLinearGroup.scalar (Fin 2)
                  (Units.map (adeleEvalRingHom v).toMonoidHom (quadNormIdele F d hσ s_w))⁻¹ *
                (q.out⁻¹ * evalGL v (diagEmb δ) * q.out)) := by
  by_cases hsp : isSplitPlace F (d := d) v
  · have hnram : v ∉ quadRamSet F d :=
      split_not_mem_quadRamSet F h2 hsp.choose_spec.choose_spec.1
        hsp.choose_spec.choose_spec.2.1 hsp.choose_spec.choose_spec.2.2.1
    simp only [hnram, ↓reduceIte, one_mul]
    exact twistedLocOrbitalTerm_word_eq_split F h2 hσ 𝔫 hn hδ hnorm s_w hsp
  · let hw := nonSplitWitness F h2 hσ hsp
    have hwb : hw.choose.below F = v := hw.choose_spec.1
    rw [← hwb]
    exact twistedLocOrbitalTerm_word_eq_nonsplit F hd hd8 h2 hσ 𝔫 hsplit_n hn hδ hnorm s_w hw.choose_spec.2.1

end Lib.HilbertGalois
