module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorBaseDefs
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorLocalMatch
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorTwistedTorus
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceNormAux
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorNonNorm
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorPlaces
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorProj
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Local vanishing for non-norm elliptic elements on base-change words

* `base_local_word_eq_zero_of_not_isLocalTwistedNormAt`:
  vanishing of the base local orbital integral at a non-split place `w` where `¬ IsLocalTwistedNormAt`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

omit [Algebra F New.Ω] in
lemma baseFactorTau_eq_baseTorusVolumeFactor (δ : GL (Fin 2) F) (𝔫 : (Ideal (𝓞 F))⁰) :
    baseFactorTau δ 𝔫 = baseTorusVolumeFactor δ 𝔫 := by
  dsimp only [baseFactorTau, baseTorusVolumeFactor]
  rw [Nat.card_congr (quotSubgroupOfEquiv (elemCentralizer_map_le_adelicCent δ))]

lemma ramNormCoeff_prod_mul_relIndex {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    {𝔫 : (Ideal (𝓞 F))⁰}
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂) :
    ((quadRamBaseSubgroup F d 𝔫).relIndex (K1 𝔫) : ℂ) *
      ∏ v ∈ (quadRamSet_finite F d).toFinset, ramNormCoeff v = 1 := by
  let R := (quadRamSet_finite F d).toFinset
  let Q : R → Type := fun u ↦ New.localIntGL (Fin 2) u.1 ⧸
    (localRamBaseSubgroup u.1).subgroupOf (New.localIntGL (Fin 2) u.1)
  have hcop := not_dvd_quadRamSet_of_hsplit F h2 hsplit_n
  have _ : Finite (K1 𝔫 ⧸ (quadRamBaseSubgroup F d 𝔫).subgroupOf (K1 𝔫)) :=
    finite_K1_quot_quadRamBase F d 𝔫
  have _ : Finite (∀ v : R, Q v) := Finite.of_equiv _ (quadRamK1QuotEquiv F d 𝔫 hcop)
  have hfin_v (v : R) : Finite (Q v) :=
    Finite.of_injective (β := ∀ u : R, Q u)
      (fun x : Q v ↦ Function.update (β := Q) (fun u ↦ (QuotientGroup.mk 1 : Q u)) v x)
      fun _ _ h ↦ by simpa using congrFun h v
  have hcard : ((quadRamBaseSubgroup F d 𝔫).relIndex (K1 𝔫) : ℂ) = ∏ v : R, (Nat.card (Q v) : ℂ) := by
    rw [Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_congr (quadRamK1QuotEquiv F d 𝔫 hcop),
      Nat.card_pi, Nat.cast_prod]
  have hprod : (∏ v ∈ R, ramNormCoeff v) = (∏ v : R, (Nat.card (Q v) : ℂ))⁻¹ := by
    rw [← Finset.prod_attach R fun v ↦ ramNormCoeff v]
    dsimp only [ramNormCoeff]
    rw [Finset.prod_inv_distrib]; rfl
  have hne : (∏ v : R, (Nat.card (Q v) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ ↦ by
      have _ := hfin_v v; exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [hcard, hprod, mul_inv_cancel₀ hne]

lemma base_local_word_eq_zero_of_not_isLocalTwistedNormAt [NumberField.IsTotallyReal F]
    {d ℓ : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid}) (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid})
    {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ)
    (w : New.FinPlace (quadExtField F d)) (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hnot : ¬ IsLocalTwistedNormAt F d w hwσ δ) (s_w : (New.𝔸f (quadExtField F d))ˣ) :
    let v := w.below F
    (∑' q : DoubleCoset.Quotient (Subgroup.centralizer {evalGL v (diagEmb δ)} : Set _) (localK1 𝔫 v : Set _),
      commensIndex (maxCompactSubgroup (Subgroup.centralizer {evalGL v (diagEmb δ)}))
        (Subgroup.centralizer {evalGL v (diagEmb δ)} ⊓ (localK1 𝔫 v).map (MulAut.conj q.out).toMonoidHom) *
        (if v ∈ quadRamSet F d then localKAvg v (localRamBaseSubgroup v) (qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L) v)
          else qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L) v)
          (Matrix.GeneralLinearGroup.scalar (Fin 2)
              (Units.map (adeleEvalRingHom v).toMonoidHom (quadNormIdele F d hσ s_w))⁻¹ *
            (q.out⁻¹ * evalGL v (diagEmb δ) * q.out))) = 0 := by
  intro v
  have hv_ndvd : ¬ v.asIdeal ∣ 𝔫.1 := fun hdvd ↦ by
    obtain ⟨w₁, w₂, hne, hb₁, hb₂, hw₁₂⟩ := hsplit_n v hdvd
    exact not_split_and_nonSplit F h2 hσ hne hb₁ hb₂ hw₁₂ rfl hwσ
  have hKv : localK1 𝔫 v = New.localIntGL (Fin 2) v := localK1_eq_localIntGL_of_not_dvd_factor 𝔫 hv_ndvd
  let z_w : (New.LocField w)ˣ := Units.map (adeleEvalRingHom w).toMonoidHom s_w
  have hsv : localNormAt F hd h2 hσ w hwσ z_w =
      Units.map (adeleEvalRingHom v).toMonoidHom (quadNormIdele F d hσ s_w) :=
    Units.ext (quadNormIdele_eval_nonsplit F hd h2 hσ hwσ s_w).symm
  have hvan := local_orbital_eq_zero_of_not_isLocalTwistedNormAt_shift F hd hd8 h2 hσ w hwσ
    (reg_of_isTotallyImaginaryElliptic hδ).1 hnot (qbcDownExp F g₀.1 L v) z_w
  have hδv : evalGL v (diagEmb δ) = Matrix.GeneralLinearGroup.map (algebraMap F (New.LocField v)) δ := by
    ext i j; simp [evalGL, diagEmb, adeleEval_algebraMap]
  refine (tsum_doubleCoset_congr_K (Subgroup.centralizer {evalGL v (diagEmb δ)}) hKv fun K x ↦
    commensIndex (maxCompactSubgroup (Subgroup.centralizer {evalGL v (diagEmb δ)}))
      (Subgroup.centralizer {evalGL v (diagEmb δ)} ⊓ K.map (MulAut.conj x).toMonoidHom) *
      (if v ∈ quadRamSet F d then localKAvg v (localRamBaseSubgroup v) (qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L) v)
        else qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L) v)
        (Matrix.GeneralLinearGroup.scalar (Fin 2)
            (Units.map (adeleEvalRingHom v).toMonoidHom (quadNormIdele F d hσ s_w))⁻¹ *
          (x⁻¹ * evalGL v (diagEmb δ) * x))).trans ?_
  have hH : Subgroup.centralizer {evalGL v (diagEmb δ)} =
      Subgroup.centralizer {Matrix.GeneralLinearGroup.map (algebraMap F (New.LocField v)) δ} := by
    rw [hδv]
  refine (tsum_doubleCoset_congr_H hH (New.localIntGL (Fin 2) v) fun H x ↦
    commensIndex (maxCompactSubgroup H) (H ⊓ (New.localIntGL (Fin 2) v).map (MulAut.conj x).toMonoidHom) *
      (if v ∈ quadRamSet F d then localKAvg v (localRamBaseSubgroup v) (qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L) v)
        else qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L) v)
        (Matrix.GeneralLinearGroup.scalar (Fin 2)
            (Units.map (adeleEvalRingHom v).toMonoidHom (quadNormIdele F d hσ s_w))⁻¹ *
          (x⁻¹ * evalGL v (diagEmb δ) * x))).trans ?_
  rcases ram_or_inert_of_nonSplit F h2 hσ hwσ with ⟨_, hram, hv_ram⟩ | ⟨hq, _, _, hnram⟩
  · change v ∈ quadRamSet F d at hv_ram
    have hsmul (x : GL (Fin 2) (New.LocField v)) :
        qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L) v x =
          ramNormCoeff v • localRamHeckeTPow F d w hwσ (qbcDownExp F g₀.1 L v) x := by
      dsimp only [qbcDownLocFactor]; split_ifs
      exact congrArg (ramNormCoeff v • ·) (congrFun (localRamHeckeTPowAt_eq F h2 hwσ hram _) x)
    have hKAvg_smul (x : GL (Fin 2) (New.LocField v)) :
        localKAvg v (localRamBaseSubgroup v) (qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L) v) x =
          ramNormCoeff v * localKAvg v (localRamBaseSubgroup v)
            (localRamHeckeTPow F d w hwσ (qbcDownExp F g₀.1 L v)) x := by
      simp only [localKAvg, hsmul, smul_eq_mul, tsum_mul_left]; ring
    have hpull :
        (∑' q : DoubleCoset.Quotient
            (Subgroup.centralizer {Matrix.GeneralLinearGroup.map (algebraMap F (New.LocField v)) δ} : Set _)
            (New.localIntGL (Fin 2) v : Set _),
          commensIndex (maxCompactSubgroup (Subgroup.centralizer
              {Matrix.GeneralLinearGroup.map (algebraMap F (New.LocField v)) δ}))
            (Subgroup.centralizer {Matrix.GeneralLinearGroup.map (algebraMap F (New.LocField v)) δ} ⊓
              (New.localIntGL (Fin 2) v).map (MulAut.conj q.out).toMonoidHom) *
            (if v ∈ quadRamSet F d then localKAvg v (localRamBaseSubgroup v) (qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L) v)
              else qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L) v)
              (Matrix.GeneralLinearGroup.scalar (Fin 2)
                  (Units.map (adeleEvalRingHom v).toMonoidHom (quadNormIdele F d hσ s_w))⁻¹ *
                (q.out⁻¹ * evalGL v (diagEmb δ) * q.out))) =
        ramNormCoeff v * ∑' q : DoubleCoset.Quotient
          (Subgroup.centralizer {Matrix.GeneralLinearGroup.map (algebraMap F (New.LocField v)) δ} : Set _)
          (New.localIntGL (Fin 2) v : Set _),
          commensIndex (maxCompactSubgroup (Subgroup.centralizer
              {Matrix.GeneralLinearGroup.map (algebraMap F (New.LocField v)) δ}))
            (Subgroup.centralizer {Matrix.GeneralLinearGroup.map (algebraMap F (New.LocField v)) δ} ⊓
              (New.localIntGL (Fin 2) v).map (MulAut.conj q.out).toMonoidHom) *
            localKAvg v (localRamBaseSubgroup v) (fun g ↦ localRamHeckeTPow F d w hwσ (qbcDownExp F g₀.1 L v)
              (Matrix.GeneralLinearGroup.scalar (Fin 2) (localNormAt F hd h2 hσ w hwσ z_w)⁻¹ * g))
              (q.out⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F (New.LocField v)) δ * q.out) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun q ↦ ?_
      rw [ite_eq_left hv_ram, hδv, ← hsv, hKAvg_smul, localKAvg_shift_scalar]; ring
    rw [hpull, hvan.2 hram, mul_zero]
  · change v ∉ quadRamSet F d at hnram
    have hloc : qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L) v =
        localConvPow v (New.localIntGL (Fin 2) v) (localInertBaseFn v) (qbcDownExp F g₀.1 L v) := by
      dsimp only [qbcDownLocFactor]; rw [dite_eq_right_iff.mpr fun h ↦ absurd h hnram,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨w, rfl, hq⟩ h]
    have hpull :
        (∑' q : DoubleCoset.Quotient
            (Subgroup.centralizer {Matrix.GeneralLinearGroup.map (algebraMap F (New.LocField v)) δ} : Set _)
            (New.localIntGL (Fin 2) v : Set _),
          commensIndex (maxCompactSubgroup (Subgroup.centralizer
              {Matrix.GeneralLinearGroup.map (algebraMap F (New.LocField v)) δ}))
            (Subgroup.centralizer {Matrix.GeneralLinearGroup.map (algebraMap F (New.LocField v)) δ} ⊓
              (New.localIntGL (Fin 2) v).map (MulAut.conj q.out).toMonoidHom) *
            (if v ∈ quadRamSet F d then localKAvg v (localRamBaseSubgroup v) (qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L) v)
              else qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L) v)
              (Matrix.GeneralLinearGroup.scalar (Fin 2)
                  (Units.map (adeleEvalRingHom v).toMonoidHom (quadNormIdele F d hσ s_w))⁻¹ *
                (q.out⁻¹ * evalGL v (diagEmb δ) * q.out))) =
        ∑' q : DoubleCoset.Quotient
          (Subgroup.centralizer {Matrix.GeneralLinearGroup.map (algebraMap F (New.LocField v)) δ} : Set _)
          (New.localIntGL (Fin 2) v : Set _),
          commensIndex (maxCompactSubgroup (Subgroup.centralizer
              {Matrix.GeneralLinearGroup.map (algebraMap F (New.LocField v)) δ}))
            (Subgroup.centralizer {Matrix.GeneralLinearGroup.map (algebraMap F (New.LocField v)) δ} ⊓
              (New.localIntGL (Fin 2) v).map (MulAut.conj q.out).toMonoidHom) *
            localConvPow v (New.localIntGL (Fin 2) v) (localInertBaseFn v) (qbcDownExp F g₀.1 L v)
              (Matrix.GeneralLinearGroup.scalar (Fin 2) (localNormAt F hd h2 hσ w hwσ z_w)⁻¹ *
                (q.out⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F (New.LocField v)) δ * q.out)) := by
      refine tsum_congr fun q ↦ ?_
      rw [ite_eq_right hnram, hloc, hδv, ← hsv]
    exact hpull.trans (hvan.1 hq)

section SumAndTestFn

omit [Algebra F New.Ω] in
private lemma list_map_sum_finite_support {α ι : Type*} (xs : List ι) (f : ι → α → ℂ)
    (hf : ∀ i ∈ xs, Set.Finite {a : α | f i a ≠ 0}) :
    Set.Finite {a : α | (xs.map fun i ↦ f i a).sum ≠ 0} := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hxs := ih fun i hi ↦ hf i (List.mem_cons_of_mem x hi)
    refine ((hf x List.mem_cons_self).union hxs).subset fun a ha ↦ ?_
    simp only [List.map_cons, List.sum_cons, Set.mem_union, Set.mem_ofPred_eq] at ha ⊢
    by_contra! h; exact ha (by rw [h.1, h.2, add_zero])

omit [Algebra F New.Ω] in
lemma tsum_list_map_eq {α ι : Type*} (xs : List ι) (f : ι → α → ℂ)
    (hf : ∀ i ∈ xs, Set.Finite {a : α | f i a ≠ 0}) :
    (∑' a : α, (xs.map fun i ↦ f i a).sum) = (xs.map fun i ↦ ∑' a : α, f i a).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : Summable (f x) :=
      summable_of_ne_finset_zero (s := (hf x List.mem_cons_self).toFinset)
        fun a ha ↦ by_contra fun h ↦ ha ((Set.Finite.mem_toFinset _).mpr h)
    have hxs_fin := list_map_sum_finite_support xs f fun i hi ↦ hf i (List.mem_cons_of_mem x hi)
    have hxs : Summable fun a ↦ (xs.map fun i ↦ f i a).sum :=
      summable_of_ne_finset_zero (s := hxs_fin.toFinset)
        fun a ha ↦ by_contra fun h ↦ ha ((Set.Finite.mem_toFinset _).mpr h)
    simp only [List.map_cons, List.sum_cons]
    rw [Summable.tsum_add hx hxs, ih fun i hi ↦ hf i (List.mem_cons_of_mem x hi)]

omit [Algebra F New.Ω] in
lemma isGL2TestFn_shift_scalar {K : Type} [Field K] [NumberField K]
    {U : Subgroup (GL (Fin 2) (New.𝔸f K))} {φ : GL (Fin 2) (New.𝔸f K) → ℂ}
    (hφ : IsGL2TestFn U φ) (s : (New.𝔸f K)ˣ) :
    IsGL2TestFn U (fun g ↦ φ (scalarGL s * g)) := by
  have hcomm (g : GL (Fin 2) (New.𝔸f K)) : scalarGL s * g = g * scalarGL s :=
    Units.ext <| Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]
  refine ⟨fun k hk g ↦ by dsimp only; rw [← mul_assoc, hcomm k, mul_assoc, hφ.1 k hk],
    fun k hk g ↦ by dsimp only; rw [← mul_assoc]; exact hφ.2.1 k hk _, ?_⟩
  let toQ : (GL (Fin 2) (New.𝔸f K) ⧸ U) → (GL (Fin 2) (New.𝔸f K) ⧸ U) :=
    fun q ↦ QuotientGroup.mk (scalarGL s * q.out)
  have hinj : Function.Injective toQ := fun q₁ q₂ h ↦ by
    have hq' : (scalarGL s * q₁.out)⁻¹ * (scalarGL s * q₂.out) ∈ U := QuotientGroup.eq.mp h
    have hq : q₁.out⁻¹ * q₂.out ∈ U := by
      rwa [show q₁.out⁻¹ * q₂.out = (scalarGL s * q₁.out)⁻¹ * (scalarGL s * q₂.out) by
        rw [mul_inv_rev, ← mul_assoc, mul_assoc q₁.out⁻¹, inv_mul_cancel, mul_one]]
    rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂, QuotientGroup.eq]
    exact hq
  refine (hφ.2.2.preimage (Set.InjOn.mono (Set.subset_univ _) fun _ _ _ _ h ↦ hinj h)).subset
    fun q hq ↦ ?_
  have hu : (toQ q).out⁻¹ * (scalarGL s * q.out) ∈ U :=
    QuotientGroup.eq.mp (QuotientGroup.out_eq' (toQ q))
  change φ (toQ q).out ≠ 0
  have heq : (toQ q).out = scalarGL s * q.out * ((toQ q).out⁻¹ * (scalarGL s * q.out))⁻¹ := by group
  rw [heq, hφ.2.1 _ (U.inv_mem hu)]
  exact hq

lemma summable_quadTwisted_word_term [NumberField.IsTotallyReal F] {d ℓ : ℕ}
    [NumberField.IsTotallyReal (quadExtField F d)] (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid})
    (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}) {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ)
    {γ : GL (Fin 2) (quadExtField F d)}
    (hnorm : quadTwistedNormGL2 F d γ = Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ)
    (s_w : (New.𝔸f (quadExtField F d))ˣ) (n : New.FinPlace (quadExtField F d) → ℕ) :
    Set.Finite {q : Quotient (quadTwistedEllDoubleCosetSetoid F d 𝔫 γ) |
      (quadTwistedEllStabCard F d 𝔫 γ q.out : ℂ)⁻¹ *
        pureTensorGL2 (localK1 (quadExtLevel F d 𝔫)) (qbcUpPlaces F g₀.1 L)
          (qbcUpLocFactor F d 𝔫 n)
          (scalarGL s_w⁻¹ * (q.out⁻¹ * diagEmb γ * quadSigmaGL2Adele F d q.out)) ≠ 0} := by
  have hγ : IsQuadTwistedElliptic F d γ :=
    (isQuadTwistedElliptic_iff F h2 hσ γ).mpr ⟨δ, 1, by simp [hnorm], hδ⟩
  have hφ₀ := isGL2TestFn_shift_scalar (isGL2TestFn_pureTensorGL2
    (mem_K1_iff_forall_evalAt (quadExtLevel F d 𝔫)) (qbcUpPlaces F g₀.1 L)
    fun w _ ↦ isLocalTestFn_qbcUpLocFactor F d 𝔫 n w) s_w⁻¹
  exact (finite_quadTwistedEllDoubleCoset_support F h2 hσ 𝔫 hγ hφ₀).subset fun q hq ↦
    right_ne_zero_of_mul hq

end SumAndTestFn

end Lib.HilbertGalois
