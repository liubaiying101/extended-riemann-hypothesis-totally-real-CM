module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOps
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceTestFnRamBridge
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceTestFnSupport
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceTestFnWord
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceTestFnWordDefs
public import Lib.HilbertGalois.Quaternion.QuadTwistedBergman
public import Lib.HilbertGalois.Quaternion.QuadTwistedConj
public import Lib.HilbertGalois.Quaternion.QuadTwistedTraceT2
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceTestFnWordDown
import Lib.HilbertGalois.Quaternion.QuadTwistedTrace
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Final pure-tensor test-function assembly for `QuadBaseChangeTrace`

* `supportedOnTrUnitDetPos_qbcProj_conv_wordDown`: `φ_F := qbcProjTestFn ⋆ qbcWordTestFnDown`
  satisfies `SupportedOnTrUnitDetPos v₀ φ_F` for `g₀ = .splitUMul v₀ hv₀ w₁ w₂`.
* `twisted_trUnitDetPos_qbcWordTestFnUp`: `φ₀ := qbcWordTestFnUp` satisfies the twisted
  trace-unit and positive-determinant-order hypothesis `htr₀` at `(w₁, w₂)`.
* `trace_qbcOpDown_word_eq_ellipticSum` and `trace_qbcOpUp_word_eq_twistedEllipticSum`:
  connect `Tr(word(opDown) | QuadBCSubspace)` and `Tr(σ ∘ word(opUp) | CuspFormsChar)` to their
  respective elliptic and twisted elliptic orbital sums.
* `qbcProj_conv_wordDown_eq_sum` and `charProj_conv_wordUp_eq_sum`: explicit ray-class-sum
  pure-tensor formulas for both orbital sides.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

section TestFnAssembly

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

private lemma detOrdAt_eq_of_val_det {K : Type} [Field K] [NumberField K]
    (v : New.FinPlace K) (g : GL (Fin 2) (New.𝔸f K)) {m : ℕ}
    (hdet : Valued.v ((Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) g).det : New.LocField v) =
      WithZero.exp (-(m : ℤ))) :
    detOrdAt v g = (m : ℤ) := by
  have hev : ((Matrix.GeneralLinearGroup.map (adeleEvalRingHom v) g).det : New.LocField v) =
      (g.det : New.𝔸f K) v := by
    rw [Matrix.GeneralLinearGroup.map_det]; rfl
  rw [detOrdAt, adicOrd_def, ← hev, hdet, WithZero.log_exp, neg_neg]

private lemma list_sum_apply {α β : Type*} [AddCommMonoid β] (xs : List (α → β)) (a : α) :
    xs.sum a = (xs.map fun f ↦ f a).sum := by
  induction xs <;> simp [*]

lemma gl2Conv_charProjTestFn_eq {E : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
    (𝔫 : (Ideal (𝓞 E))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep : NarrowRayClassGroup 𝔫 → idealsPrimeTo (narrowRayModulus 𝔫))
    {φ : GL (Fin 2) (New.𝔸f E) → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (g : GL (Fin 2) (New.𝔸f E)) :
    letI := Fintype.ofFinite (NarrowRayClassGroup 𝔫)
    gl2Conv (K1 𝔫) (charProjTestFn 𝔫 ψ rep) φ g =
      ((Nat.card (NarrowRayClassGroup 𝔫) : ℂ)⁻¹) *
        ∑ c : NarrowRayClassGroup 𝔫,
          ((ψ c)⁻¹ : ℂ) * φ (scalarGL (primeToIdele 𝔫 (rep c))⁻¹ * g) := by
  have hfin : Finite (NarrowRayClassGroup 𝔫) := finite_narrowRayClassGroup_ops 𝔫
  let _ : Fintype (NarrowRayClassGroup 𝔫) := Fintype.ofFinite _
  let S := (isGL2TestFn_charProjTestFn 𝔫 ψ rep).2.2.toFinset ∪
    Finset.univ.biUnion fun c : NarrowRayClassGroup 𝔫 ↦
      (isGL2TestFn_centralCosetTestFn E (K1 𝔫) (primeToIdele 𝔫 (rep c))).2.2.toFinset
  rw [gl2Conv, tsum_eq_sum (s := S) fun q hq ↦ by
    have h0 : charProjTestFn 𝔫 ψ rep q.out = 0 := Classical.byContradiction fun hne ↦
      hq (Finset.mem_union_left _ ((isGL2TestFn_charProjTestFn 𝔫 ψ rep).2.2.mem_toFinset.mpr hne))
    simp [h0]]
  have hchar (x : GL (Fin 2) (New.𝔸f E)) : charProjTestFn 𝔫 ψ rep x =
      ((Nat.card (NarrowRayClassGroup 𝔫) : ℂ)⁻¹) *
        ∑ c : NarrowRayClassGroup 𝔫,
          ((ψ c)⁻¹ : ℂ) * centralCosetTestFn E (K1 𝔫) (primeToIdele 𝔫 (rep c)) x := by
    simp only [charProjTestFn, centralCosetTestFn, tsum_fintype]
  simp only [hchar, mul_assoc, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 2
  rw [← gl2Conv_centralCosetTestFn_left E (primeToIdele 𝔫 (rep c)) hφ g, gl2Conv]
  refine (tsum_eq_sum (s := S) fun q hq ↦ ?_).symm
  have h0 : centralCosetTestFn E (K1 𝔫) (primeToIdele 𝔫 (rep c)) q.out = 0 :=
    Classical.byContradiction fun hne ↦ hq (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨c, Finset.mem_univ _, (isGL2TestFn_centralCosetTestFn E (K1 𝔫) _).2.2.mem_toFinset.mpr hne⟩))
  rw [h0, zero_mul]

theorem qbcProj_conv_wordDown_eq_sum [NumberField.IsTotallyReal F] {d ℓ k : ℕ}
    (hd : 0 < d) (hd8 : d % 8 = 1) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    (g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid}) (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid})
    (g : GL (Fin 2) (New.𝔸f F)) :
    letI := Fintype.ofFinite (NarrowRayClassGroup (quadExtLevel F d 𝔫))
    gl2Conv (quadRamBaseSubgroup F d 𝔫) (qbcProjTestFn F h2 hσ 𝔫 χ rep₀)
        (qbcWordTestFnDown F d ℓ k 𝔫 g₀ L) g =
      ((Nat.card (NarrowRayClassGroup (quadExtLevel F d 𝔫)) : ℂ)⁻¹) *
        (((2 : ℂ) ^ qbcWordAddCount F g₀.1 L) * qbcWordScalar F k 𝔫 g₀.1 L) *
        ∑ c₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫),
          ((quadExtChar F d 𝔫 χ c₀)⁻¹ : ℂ) *
            pureTensorGL2 (localQuadRamSubgroup F d 𝔫) (qbcDownPlaces F d g₀.1 L)
              (qbcDownLocFactor F h2 𝔫 (qbcDownExp F g₀.1 L))
              (scalarGL (quadNormIdele F d hσ (primeToIdele (quadExtLevel F d 𝔫) (rep₀ c₀)))⁻¹ * g) := by
  have hP := isGL2TestFn_charProjNormTestFn F hσ 𝔫 χ rep₀
  have hR := isGL2TestFn_ramProjTestFn F hd hd8 h2 hσ 𝔫 hsplit_n
  have hW := isGL2TestFn_qbcWordTestFnDown F (k := k) hd hd8 h2 hσ 𝔫 hsplit_n g₀ L
  rw [qbcProjTestFn, gl2Conv_assoc F hP hR hW,
    gl2Conv_charProjNormTestFn_eq F hσ 𝔫 χ rep₀ (isGL2TestFn_gl2Conv hR hW) g,
    gl2Conv_ramProj_qbcWordTestFnDown_eq_pureTensor F hd hd8 h2 hσ 𝔫 hsplit_n g₀ L]
  simp only [Pi.smul_apply, smul_eq_mul,
    show ∀ a b c : ℂ, a * (b * c) = b * (a * c) from fun _ _ _ ↦ by ring,
    ← Finset.mul_sum]
  ring

theorem charProj_conv_wordUp_eq_sum {d ℓ k : ℕ} (hk2 : 2 ≤ k)
    [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    (g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid}) (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid})
    (g : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
    letI := Fintype.ofFinite (NarrowRayClassGroup (quadExtLevel F d 𝔫))
    let 𝔫₀ := quadExtLevel F d 𝔫
    gl2Conv (K1 𝔫₀) (charProjTestFn 𝔫₀ (quadExtChar F d 𝔫 χ) rep₀)
        (qbcWordTestFnUp F d ℓ k 𝔫 g₀ L) g =
      ((Nat.card (NarrowRayClassGroup 𝔫₀) : ℂ)⁻¹) * qbcWordScalar F k 𝔫 g₀.1 L *
        ∑ c₀ : NarrowRayClassGroup 𝔫₀,
          ((quadExtChar F d 𝔫 χ c₀)⁻¹ : ℂ) *
            ((qbcWordUpExps F g₀.1 L).map fun n ↦
              pureTensorGL2 (localK1 𝔫₀) (qbcUpPlaces F g₀.1 L) (qbcUpLocFactor F d 𝔫 n)
                (scalarGL (primeToIdele 𝔫₀ (rep₀ c₀))⁻¹ * g)).sum := by
  have hW : IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) (qbcWordTestFnUp F d ℓ k 𝔫 g₀ L) :=
    isGL2TestFn_gl2ConvNonempty _ (isGL2TestFn_qbcGenTestFnUp F _ g₀.1) fun φ hφ ↦ by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hφ; exact isGL2TestFn_qbcGenTestFnUp F _ a.1
  dsimp only
  rw [gl2Conv_charProjTestFn_eq (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ) rep₀ hW g,
    qbcWordTestFnUp_eq_sum_pureTensor F hk2 h2 hσ 𝔫 g₀ L]
  simp only [Pi.smul_apply, smul_eq_mul, list_sum_apply, List.map_map, Function.comp_def,
    show ∀ a b c : ℂ, a * (b * c) = b * (a * c) from fun _ _ _ ↦ by ring,
    ← Finset.mul_sum]
  ring

theorem supportedOnTrUnitDetPos_qbcProj_conv_wordDown [NumberField.IsTotallyReal F]
    {d ℓ k : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    {v₀ : New.FinPlace F} (hv₀_dvd : v₀.asIdeal ∣ 𝔫.1) (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal)
    {w₁ w₂ : New.FinPlace (quadExtField F d)}
    (hg₀ : (QBCGen.splitUMul (F := F) (d := d) (ℓ := ℓ) (𝔫 := 𝔫) v₀ hv₀ w₁ w₂).IsValid)
    (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}) :
    SupportedOnTrUnitDetPos v₀
      (gl2Conv (quadRamBaseSubgroup F d 𝔫) (qbcProjTestFn F h2 hσ 𝔫 χ rep₀)
        (qbcWordTestFnDown F d ℓ k 𝔫 ⟨.splitUMul v₀ hv₀ w₁ w₂, hg₀⟩ L)) := by
  have hfin : Finite (NarrowRayClassGroup (quadExtLevel F d 𝔫)) :=
    finite_narrowRayClassGroup_ops (quadExtLevel F d 𝔫)
  let _ : Fintype (NarrowRayClassGroup (quadExtLevel F d 𝔫)) := Fintype.ofFinite _
  intro g hg
  rw [qbcProj_conv_wordDown_eq_sum F hd hd8 h2 hσ 𝔫 hsplit_n χ rep₀] at hg
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hg)
  have hpt := right_ne_zero_of_mul hc₀
  have hs_v0 : ((quadNormIdele F d hσ
      (primeToIdele (quadExtLevel F d 𝔫) (rep₀ c₀)) : (New.𝔸f F)ˣ) : New.𝔸f F) v₀ = 1 :=
    quadNormIdele_apply_eq_one_of_dvd F hσ
      (fun w hw ↦ primeToIdele_apply_eq_one (quadExtLevel F d 𝔫) (rep₀ c₀) hw) hv₀_dvd
  let x := scalarGL (quadNormIdele F d hσ (primeToIdele (quadExtLevel F d 𝔫) (rep₀ c₀)))⁻¹ * g
  have hmap_v0 : Matrix.GeneralLinearGroup.map (adeleEvalRingHom v₀) x =
      Matrix.GeneralLinearGroup.map (adeleEvalRingHom v₀) g := by
    have hs1 : Matrix.GeneralLinearGroup.map (adeleEvalRingHom v₀)
        (scalarGL (quadNormIdele F d hσ (primeToIdele (quadExtLevel F d 𝔫) (rep₀ c₀)))) = 1 :=
      Units.ext <| Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [scalarGL] <;> exact hs_v0
    rw [show x = (scalarGL (quadNormIdele F d hσ (primeToIdele (quadExtLevel F d 𝔫) (rep₀ c₀))))⁻¹ * g by
        rw [← map_inv (scalarGL (F := F))],
      map_mul, map_inv, hs1, inv_one, one_mul]
  let S := qbcDownPlaces F d (.splitUMul v₀ hv₀ w₁ w₂) L
  let m := qbcDownExp F (.splitUMul v₀ hv₀ w₁ w₂) L
  have hv₀S : v₀ ∈ S := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have hloc_nz : qbcDownLocFactor F h2 𝔫 m v₀
      (Matrix.GeneralLinearGroup.map (adeleEvalRingHom v₀) x) ≠ 0 := by
    by_contra h0
    apply hpt
    dsimp only [pureTensorGL2]
    split_ifs
    · exact Finset.prod_eq_zero hv₀S h0
    · rfl
  have hnram := split_not_mem_quadRamSet F h2 hg₀.1 hg₀.2.1 hg₀.2.2.1
  have hni : ¬ ∃ w : New.FinPlace (quadExtField F d), w.below F = v₀ ∧ w.q = v₀.q ^ 2 :=
    fun ⟨w, hwb, hqw⟩ ↦ not_inert_of_split F h2 hg₀.1 hg₀.2.1 hg₀.2.2.1 hwb hqw
  rw [hmap_v0] at hloc_nz
  simp only [qbcDownLocFactor, hnram, ↓reduceDIte, hni, ↓reduceIte] at hloc_nz
  have hm_ge : 2 ≤ m v₀ := by simp [m, qbcDownExp, qbcGenExpDown]
  obtain ⟨hset, hdet⟩ := localConvPow_localHeckeK1_support hv₀_dvd (by omega) hloc_nz
  refine ⟨by rw [detOrdAt_eq_of_val_det v₀ g hdet]; omega, ?_⟩
  exact val_trace_eq_one_of_mem_trUnitDetPosSet hset

theorem twisted_trUnitDetPos_qbcWordTestFnUp {d ℓ k : ℕ} (hk2 : 2 ≤ k)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) {v₀ : New.FinPlace F} (hv₀_dvd : v₀.asIdeal ∣ 𝔫.1)
    (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal) {w₁ w₂ : New.FinPlace (quadExtField F d)}
    (hg₀ : (QBCGen.splitUMul (F := F) (d := d) (ℓ := ℓ) (𝔫 := 𝔫) v₀ hv₀ w₁ w₂).IsValid)
    (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid})
    (g : GL (Fin 2) (New.𝔸f (quadExtField F d)))
    (hg : qbcWordTestFnUp F d ℓ k 𝔫 ⟨.splitUMul v₀ hv₀ w₁ w₂, hg₀⟩ L g ≠ 0) :
    2 ≤ detOrdAt w₁ g + detOrdAt w₂ g ∧
    Valued.v (((g * quadSigmaGL2Adele F d g : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
      Matrix (Fin 2) (Fin 2) (New.𝔸f (quadExtField F d))) 0 0 w₁ +
    ((g * quadSigmaGL2Adele F d g : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
      Matrix (Fin 2) (Fin 2) (New.𝔸f (quadExtField F d))) 1 1 w₁) = 1 := by
  let 𝔫₀ := quadExtLevel F d 𝔫
  let S₀ := qbcUpPlaces F (.splitUMul (F := F) (d := d) (ℓ := ℓ) (𝔫 := 𝔫) v₀ hv₀ w₁ w₂) L
  rw [qbcWordTestFnUp_eq_sum_pureTensor F hk2 h2 hσ 𝔫] at hg
  have hsum := right_ne_zero_of_mul hg
  rw [list_sum_apply] at hsum
  have hex : ∃ n ∈ qbcWordUpExps F (.splitUMul (F := F) (d := d) (ℓ := ℓ) (𝔫 := 𝔫) v₀ hv₀ w₁ w₂) L,
      pureTensorGL2 (localK1 𝔫₀) S₀ (qbcUpLocFactor F d 𝔫 n) g ≠ 0 := by
    by_contra! hzero
    exact hsum (List.sum_eq_zero fun y hy ↦ by
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hy
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hφ
      exact hzero n hn)
  obtain ⟨n, hn, hpt⟩ := hex
  have hw₁S : w₁ ∈ S₀ := Finset.mem_union_left _ (Finset.mem_insert_self w₁ {w₂})
  have hw₂S : w₂ ∈ S₀ := Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂))
  have hloc_nz (w : New.FinPlace (quadExtField F d)) (hw : w ∈ S₀) :
      qbcUpLocFactor F d 𝔫 n w (Matrix.GeneralLinearGroup.map (adeleEvalRingHom w) g) ≠ 0 := fun h0 ↦
    hpt (by dsimp only [pureTensorGL2]; split_ifs; exact Finset.prod_eq_zero hw h0; rfl)
  have hw_dvd (w : New.FinPlace (quadExtField F d)) (hb : w.below F = v₀) : w.asIdeal ∣ 𝔫₀.1 := by
    refine Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mpr ?_)
    change 𝔫.1 ≤ (w.below F).asIdeal
    rw [hb]
    exact Ideal.dvd_iff_le.mp hv₀_dvd
  obtain ⟨hn1, hn2⟩ := mem_qbcWordUpExps_splitUMul_pos F hv₀ hg₀ L hn
  obtain ⟨hset₁, hdet₁⟩ := localConvPow_localHeckeK1_support (hw_dvd w₁ hg₀.2.1) hn1 (hloc_nz w₁ hw₁S)
  obtain ⟨hset₂, hdet₂⟩ := localConvPow_localHeckeK1_support (hw_dvd w₂ hg₀.2.2.1) hn2 (hloc_nz w₂ hw₂S)
  refine ⟨by rw [detOrdAt_eq_of_val_det w₁ g hdet₁, detOrdAt_eq_of_val_det w₂ g hdet₂]; omega, ?_⟩
  have hσ_map : Matrix.GeneralLinearGroup.map (adeleEvalRingHom w₁) (quadSigmaGL2Adele F d g) =
      Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hg₀.2.2.2.1)
        (Matrix.GeneralLinearGroup.map (adeleEvalRingHom w₂) g) :=
    Units.ext <| Matrix.ext fun i j ↦ by
      change quadSigmaAdele F d (g i j) w₁ =
        New.locMap (quadExtGalAut F d).toRingHom hg₀.2.2.2.1 (g i j w₂)
      rw [quadSigmaAdele]
      exact New.adeleMap_apply _ hg₀.2.2.2.1 (g i j)
  have hsetσ : Matrix.GeneralLinearGroup.map (adeleEvalRingHom w₁) (quadSigmaGL2Adele F d g) ∈
      trUnitDetPosSet w₁ :=
    hσ_map ▸ trUnitDetPosSet_map_of_isometry (New.locMap (quadExtGalAut F d).toRingHom hg₀.2.2.2.1)
      (fun x ↦ New.v_locMap_eq_of_surjective _ hg₀.2.2.2.1 (quadExtGalAut F d).surjective x) hset₂
  have hprod : Matrix.GeneralLinearGroup.map (adeleEvalRingHom w₁) (g * quadSigmaGL2Adele F d g) ∈
      trUnitDetPosSet w₁ := by
    rw [map_mul]; exact trUnitDetPosSet_mul hset₁ hsetσ
  exact val_trace_eq_one_of_mem_trUnitDetPosSet hprod

theorem trace_qbcOpDown_word_eq_ellipticSum [NumberField.IsTotallyReal F]
    (hg : 2 ≤ Module.finrank ℚ F) {d ℓ k : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (hk_odd : Odd k) (hk3 : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) (New.𝔸f F)).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    (hsq : ∀ ε : (𝓞 F)ˣ, (∀ τ : InfinitePlace F, 0 < realEmb τ ((ε : 𝓞 F) : F)) →
      ∀ v : New.FinPlace F, (d : 𝓞 F) ∈ v.asIdeal → ∃ x : 𝓞 F, (ε : 𝓞 F) - x ^ 2 ∈ v.asIdeal)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    (hrep₀ : ∀ c, rayClassMk (narrowRayModulus (quadExtLevel F d 𝔫)) (rep₀ c) = c)
    {v₀ : New.FinPlace F} (hv₀_dvd : v₀.asIdeal ∣ 𝔫.1) (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal)
    {w₁ w₂ : New.FinPlace (quadExtField F d)}
    (hg₀ : (QBCGen.splitUMul (F := F) (d := d) (ℓ := ℓ) (𝔫 := 𝔫) v₀ hv₀ w₁ w₂).IsValid)
    (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}) :
    let V := QuadBCSubspace F hd.pos hd8 h2 hσ k 𝔫 hsplit_n χ rep₀
    haveI : FiniteDimensional ℂ V :=
      finiteDimensional_quadBCSubspace F hd.pos hd8 h2 hσ k 𝔫 hsplit_n χ rep₀
    let g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid} := ⟨.splitUMul v₀ hv₀ w₁ w₂, hg₀⟩
    let φ_F := gl2Conv (quadRamBaseSubgroup F d 𝔫)
      (qbcProjTestFn F h2 hσ 𝔫 χ rep₀) (qbcWordTestFnDown F d ℓ k 𝔫 g₀ L)
    LinearMap.trace ℂ V (qbcOpDown F hd.pos hd8 h2 hσ k 𝔫 hsplit_n χ rep₀ g₀ *
      (L.map (qbcOpDown F hd.pos hd8 h2 hσ k 𝔫 hsplit_n χ rep₀)).prod) =
    ((quadRamCore F d 𝔫).relIndex (quadRamBaseSubgroup F d 𝔫) : ℂ)⁻¹ *
      ∑' c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn (quadRamModulus F d 𝔫)),
        gl2EllOrbitalTerm k (quadRamModulus F d 𝔫) (quadRamConjAvg F d 𝔫 φ_F) c' := by
  intro V g₀ φ_F
  let hφ_F : IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) φ_F :=
    isGL2TestFn_gl2Conv (isGL2TestFn_qbcProjTestFn F hd.pos hd8 h2 hσ 𝔫 hsplit_n χ rep₀)
      (isGL2TestFn_qbcWordTestFnDown F hd.pos hd8 h2 hσ 𝔫 hsplit_n g₀ L)
  rw [trace_qbcOpDown_word_eq F hd.pos hd8 h2 hσ k 𝔫 hsplit_n χ rep₀ hrep₀ g₀ L]
  exact gl2_ramBase_bergman_trace_eq_ellipticSum F hg d k hd hd8 hk_odd hk3 𝔫 hZ hsq v₀
    (split_not_mem_quadRamSet F h2 hg₀.1 hg₀.2.1 hg₀.2.2.1)
    hφ_F
    (fun _ hf ↦ gl2ConvOp_mem_cuspForms_of_isGL2TestFn F hφ_F hf)
    (supportedOnTrUnitDetPos_qbcProj_conv_wordDown F hd.pos hd8 h2 hσ 𝔫 hsplit_n χ rep₀
      hv₀_dvd hv₀ hg₀ L)

theorem trace_qbcOpUp_word_eq_twistedEllipticSum [NumberField.IsTotallyReal F]
    (hg : 2 ≤ Module.finrank ℚ F) {d ℓ k : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (hk_odd : Odd k) (hk3 : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) (New.𝔸f F)).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    (hrep₀ : ∀ c, rayClassMk (narrowRayModulus (quadExtLevel F d 𝔫)) (rep₀ c) = c)
    {v₀ : New.FinPlace F} (hv₀_dvd : v₀.asIdeal ∣ 𝔫.1) (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal)
    {w₁ w₂ : New.FinPlace (quadExtField F d)}
    (hg₀ : (QBCGen.splitUMul (F := F) (d := d) (ℓ := ℓ) (𝔫 := 𝔫) v₀ hv₀ w₁ w₂).IsValid)
    (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}) :
    let g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid} := ⟨.splitUMul v₀ hv₀ w₁ w₂, hg₀⟩
    let φ₀ := qbcWordTestFnUp F d ℓ k 𝔫 g₀ L
    LinearMap.trace ℂ (CuspFormsChar (k : ℤ) (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ))
      (((quadSigmaAction F d).restrict
        (fun _ hf ↦ quadSigmaAction_mem_cuspFormsChar F hd h2 hσ 𝔫 χ hf)) *
       (qbcOpUp F k 𝔫 χ g₀ * (L.map (qbcOpUp F k 𝔫 χ)).prod)) =
    ∑' c : Quotient (quadTwistedConjSetoid F d 𝔫),
      quadTwistedEllOrbitalTerm F d k 𝔫
        (gl2Conv (K1 (quadExtLevel F d 𝔫))
          (charProjTestFn (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ) rep₀) φ₀) c := by
  intro g₀ φ₀
  have hφ₀ := isGL2TestFn_qbcWordTestFnUp F (k := k) 𝔫 g₀ L
  have hop_eq : (gl2ConvLin (K1 (quadExtLevel F d 𝔫)) hφ₀).restrict
        (fun _ hf ↦ gl2ConvOp_mem_cuspFormsChar hφ₀ hf) =
      qbcOpUp F k 𝔫 χ g₀ * (L.map (qbcOpUp F k 𝔫 χ)).prod := by
    ext y z g
    exact congrFun (congrFun (gl2ConvOp_qbcWordTestFnUp F k 𝔫 χ g₀ L y) z) g
  rw [← hop_eq]
  exact gl2_twisted_bergman_trace_eq_ellipticSum F hg d k hd hd8 h2 hσ hk_odd hk3 𝔫 hZ χ rep₀
    hrep₀ w₁ w₂ hg₀.1 hg₀.2.2.2.1 hφ₀
    (twisted_trUnitDetPos_qbcWordTestFnUp F (by omega) h2 hσ 𝔫 hv₀_dvd hv₀ hg₀ L)

end TestFnAssembly

end Lib.HilbertGalois
