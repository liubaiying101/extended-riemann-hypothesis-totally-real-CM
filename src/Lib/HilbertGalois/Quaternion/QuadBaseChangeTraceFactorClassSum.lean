module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorOrbMatch
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOps
public import Lib.HilbertGalois.Quaternion.QuadTwistedConj
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceTestFn
import Lib.Speed

/-!
# Global class-sum reindexing and proof of `quadBC_ellipticSum_match`

* `finite_support_twisted_of_base`: finite support of `quadTwistedEllOrbitalTerm` transferred
  via `quadNormClassMap_injective`.
* `quadBC_ellipticSum_match_proved`: global elliptic matching with nonzero constant `c_bc`
  independent of the word `L`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

section ClassSumMatch

lemma finite_support_twisted_of_base [NumberField.IsTotallyReal F]
    {d ℓ k : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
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
    {v₀ : New.FinPlace F} (hv₀_dvd : v₀.asIdeal ∣ 𝔫.1) (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal)
    {w₁ w₂ : New.FinPlace (quadExtField F d)}
    (hg₀ : (QBCGen.splitUMul (F := F) (d := d) (ℓ := ℓ) (𝔫 := 𝔫) v₀ hv₀ w₁ w₂).IsValid)
    (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}) :
    let g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid} := ⟨.splitUMul v₀ hv₀ w₁ w₂, hg₀⟩
    let φ_F₀ := gl2Conv (K1 (quadExtLevel F d 𝔫))
      (charProjTestFn (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ) rep₀)
      (qbcWordTestFnUp F d ℓ k 𝔫 g₀ L)
    Set.Finite {c : Quotient (quadTwistedConjSetoid F d 𝔫) |
      quadTwistedEllOrbitalTerm F d k 𝔫 φ_F₀ c ≠ 0} := by
  intro g₀ φ_F₀
  let φ_F := gl2Conv (quadRamBaseSubgroup F d 𝔫) (qbcProjTestFn F h2 hσ 𝔫 χ rep₀)
    (qbcWordTestFnDown F d ℓ k 𝔫 g₀ L)
  have hφ_F : IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) φ_F :=
    isGL2TestFn_gl2Conv (isGL2TestFn_qbcProjTestFn F hd.pos hd8 h2 hσ 𝔫 hsplit_n χ rep₀)
      (isGL2TestFn_qbcWordTestFnDown F hd.pos hd8 h2 hσ 𝔫 hsplit_n g₀ L)
  have htr_F := supportedOnTrUnitDetPos_qbcProj_conv_wordDown F (k := k) hd.pos hd8 h2 hσ 𝔫 hsplit_n
    χ rep₀ hv₀_dvd hv₀ hg₀ L
  have hsupp_cap := finite_support_baseOrbAt_cap F hd8 hk_odd hk3 𝔫 hZ hsq hφ_F htr_F
  let Z_N := quadCenterNormSub F d 𝔫
  let Z_m := gl2CenterUnitsIn (quadRamModulus F d 𝔫)
  let Z_cap := Z_N ⊓ Z_m
  let π_N := QuotientGroup.map Z_cap Z_N (MonoidHom.id _) inf_le_left
  let S_N : Set (ConjClasses (GL (Fin 2) F ⧸ Z_N)) := (ConjClasses.map π_N) ''
    {c'' : ConjClasses (GL (Fin 2) F ⧸ Z_cap) |
      baseOrbAt F k (quadRamModulus F d 𝔫) (quadRamConjAvg F d 𝔫 φ_F) c''.out.out ≠ 0}
  have hfin_SN : S_N.Finite := hsupp_cap.image (ConjClasses.map π_N)
  have _ := finite_Z_N_quot_cap F d 𝔫
  have _ := finite_quadZ0NormOne_quot_rel F d hσ 𝔫
  have _ : Finite (gl2CenterUnitsIn 𝔫 ⧸ Z_m.subgroupOf (gl2CenterUnitsIn 𝔫)) :=
    finite_Z_n_quot_m F d 𝔫
  let S_sub : Set {c : Quotient (quadTwistedConjSetoid F d 𝔫) // IsTwistedRegularTIE F d 𝔫 c} :=
    (quadNormClassMap F d 𝔫) ⁻¹' S_N
  have hfin_sub : S_sub.Finite := hfin_SN.preimage (quadNormClassMap_injective F h2 hσ 𝔫).injOn
  refine (hfin_sub.image Subtype.val).subset fun c hc ↦ ?_
  have hc_tie := isTwistedRegularTIE_of_ne_zero F (by omega : 2 ≤ k) h2 hσ 𝔫 χ rep₀
    hv₀_dvd hv₀ hg₀ L hc
  refine ⟨⟨c, hc_tie⟩, ?_, rfl⟩
  let cN := quadNormClassMap F d 𝔫 ⟨c, hc_tie⟩
  obtain ⟨-, htr_cN, -⟩ := (quadNormClassMap_range_iff F hd h2 hσ 𝔫 cN).mp ⟨⟨c, hc_tie⟩, rfl⟩
  obtain ⟨hfin_fib, hcard_fib⟩ := card_conjClasses_fiber_of_trace_ne_zero (Z_sub := Z_cap) inf_le_left
    (quadCenterNormSub_le_gl2CenterUnits F d 𝔫) cN htr_cN
  have _ := hfin_fib
  have hne_fib : Nonempty {c'' : ConjClasses (GL (Fin 2) F ⧸ Z_cap) // ConjClasses.map π_N c'' = cN} := by
    by_contra h_empty
    rw [not_nonempty_iff] at h_empty
    have h0 : Nat.card {c'' : ConjClasses (GL (Fin 2) F ⧸ Z_cap) // ConjClasses.map π_N c'' = cN} = 0 := by
      let _ := Fintype.ofFinite
        {c'' : ConjClasses (GL (Fin 2) F ⧸ Z_cap) // ConjClasses.map π_N c'' = cN}
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
    rw [h0] at hcard_fib
    exact Nat.card_pos.ne' hcard_fib.symm
  obtain ⟨c'', hc''_map⟩ := hne_fib
  refine ⟨c'', ?_, hc''_map⟩
  have hmatch := baseOrbAt_norm_eq_twisted F hd hd8 h2 hσ hk_odd hk3 𝔫 hZ hsq hsplit_n χ rep₀
    hv₀ hg₀ L hc_tie c'' hc''_map
  have hne_rhs : ((gl2CenterUnitsIn (quadRamModulus F d 𝔫)).relIndex (gl2CenterUnitsIn 𝔫) : ℂ)⁻¹ *
      (Nat.card (quadZ0NormOne F d 𝔫 ⧸ (quadZ0Rel F d 𝔫).subgroupOf (quadZ0NormOne F d 𝔫)) : ℂ) *
      quadTwistedEllOrbitalTerm F d k 𝔫 φ_F₀ c ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (inv_ne_zero ?_) (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) hc
    rw [Subgroup.relIndex, Subgroup.index_eq_card]
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← hmatch] at hne_rhs
  exact right_ne_zero_of_mul hne_rhs

theorem quadBC_ellipticSum_match_proved [NumberField.IsTotallyReal F]
    {d ℓ k : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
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
    {v₀ : New.FinPlace F} (hv₀_dvd : v₀.asIdeal ∣ 𝔫.1) (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal)
    {w₁ w₂ : New.FinPlace (quadExtField F d)}
    (hg₀ : (QBCGen.splitUMul (F := F) (d := d) (ℓ := ℓ) (𝔫 := 𝔫) v₀ hv₀ w₁ w₂).IsValid) :
    ∃ c_bc : ℂ, c_bc ≠ 0 ∧ ∀ L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid},
      ((quadRamCore F d 𝔫).relIndex (quadRamBaseSubgroup F d 𝔫) : ℂ)⁻¹ *
        ∑' c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn (quadRamModulus F d 𝔫)),
          gl2EllOrbitalTerm k (quadRamModulus F d 𝔫)
            (quadRamConjAvg F d 𝔫 (gl2Conv (quadRamBaseSubgroup F d 𝔫)
              (qbcProjTestFn F h2 hσ 𝔫 χ rep₀)
              (qbcWordTestFnDown F d ℓ k 𝔫 ⟨.splitUMul v₀ hv₀ w₁ w₂, hg₀⟩ L))) c' =
      c_bc * ∑' c : Quotient (quadTwistedConjSetoid F d 𝔫),
        quadTwistedEllOrbitalTerm F d k 𝔫
          (gl2Conv (K1 (quadExtLevel F d 𝔫))
            (charProjTestFn (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ) rep₀)
            (qbcWordTestFnUp F d ℓ k 𝔫 ⟨.splitUMul v₀ hv₀ w₁ w₂, hg₀⟩ L)) c := by
  let Z_N := quadCenterNormSub F d 𝔫
  let Z_m := gl2CenterUnitsIn (quadRamModulus F d 𝔫)
  let Z_n := gl2CenterUnitsIn 𝔫
  let Z_cap := Z_N ⊓ Z_m
  let c_bc : ℂ :=
    (Nat.card (quadZ0NormOne F d 𝔫 ⧸ (quadZ0Rel F d 𝔫).subgroupOf (quadZ0NormOne F d 𝔫)) : ℂ) /
      (Nat.card (Z_n ⧸ Z_N.subgroupOf Z_n) : ℂ)
  have _ := finite_quadZ0NormOne_quot_rel F d hσ 𝔫
  have _ := finite_Z_quot_normSub F (d := d) 𝔫
  have _ := finite_Z_n_quot_m F d 𝔫
  have _ := finite_Z_N_quot_cap F d 𝔫
  have _ := finite_Z_m_quot_cap F d 𝔫
  refine ⟨c_bc, div_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), fun L ↦ ?_⟩
  let g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid} := ⟨.splitUMul v₀ hv₀ w₁ w₂, hg₀⟩
  let φ_F := gl2Conv (quadRamBaseSubgroup F d 𝔫) (qbcProjTestFn F h2 hσ 𝔫 χ rep₀)
    (qbcWordTestFnDown F d ℓ k 𝔫 g₀ L)
  let φ_F₀ := gl2Conv (K1 (quadExtLevel F d 𝔫))
    (charProjTestFn (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ) rep₀)
    (qbcWordTestFnUp F d ℓ k 𝔫 g₀ L)
  have hφ_F : IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) φ_F :=
    isGL2TestFn_gl2Conv (isGL2TestFn_qbcProjTestFn F hd.pos hd8 h2 hσ 𝔫 hsplit_n χ rep₀)
      (isGL2TestFn_qbcWordTestFnDown F hd.pos hd8 h2 hσ 𝔫 hsplit_n g₀ L)
  have htr_F := supportedOnTrUnitDetPos_qbcProj_conv_wordDown F (k := k) hd.pos hd8 h2 hσ 𝔫 hsplit_n
    χ rep₀ hv₀_dvd hv₀ hg₀ L
  have hlift := sum_gl2EllOrbitalTerm_eq_sum_cap F hd8 hk_odd hk3 𝔫 hZ hsq hφ_F htr_F
  have hsupp_cap := finite_support_baseOrbAt_cap F hd8 hk_odd hk3 𝔫 hZ hsq hφ_F htr_F
  have hsupp_tw := finite_support_twisted_of_base F hd hd8 h2 hσ hk_odd hk3 𝔫 hZ hsq hsplit_n χ rep₀
    hv₀_dvd hv₀ hg₀ L
  let π_N := QuotientGroup.map Z_cap Z_N (MonoidHom.id _) inf_le_left
  let S_range : Finset (ConjClasses (GL (Fin 2) F ⧸ Z_N)) :=
    hsupp_tw.toFinset.attach.image fun c ↦ quadNormClassMap F d 𝔫 ⟨c.1,
      isTwistedRegularTIE_of_ne_zero F (by omega : 2 ≤ k) h2 hσ 𝔫 χ rep₀ hv₀_dvd hv₀ hg₀ L
        (hsupp_tw.mem_toFinset.mp c.2)⟩
  have hmaps : ∀ c'' ∈ hsupp_cap.toFinset, ConjClasses.map π_N c'' ∈ S_range := fun c'' hc'' ↦ by
    have hne : baseOrbAt F k (quadRamModulus F d 𝔫) (quadRamConjAvg F d 𝔫 φ_F) c''.out.out ≠ 0 :=
      hsupp_cap.mem_toFinset.mp hc''
    have hrange : ConjClasses.map π_N c'' ∈ Set.range (quadNormClassMap F d 𝔫) := by
      by_contra hnot
      exact hne (baseOrbAt_word_eq_zero_of_not_range F hd hd8 h2 hσ 𝔫 hsplit_n χ rep₀ hv₀_dvd hv₀
        hg₀ L hsq c'' hnot)
    obtain ⟨⟨c, hc_tie⟩, hcN⟩ := hrange
    have hmatch := baseOrbAt_norm_eq_twisted F hd hd8 h2 hσ hk_odd hk3 𝔫 hZ hsq hsplit_n χ rep₀
      hv₀ hg₀ L hc_tie c'' hcN.symm
    have hc_tw : c ∈ hsupp_tw.toFinset := hsupp_tw.mem_toFinset.mpr (by
      intro h0
      dsimp only at h0 hmatch
      rw [h0, mul_zero] at hmatch
      have hram_ne : ((quadRamCore F d 𝔫).relIndex (quadRamBaseSubgroup F d 𝔫) : ℂ)⁻¹ ≠ 0 := by
        have _ := finite_quadRamBaseQuot F d 𝔫
        rw [Subgroup.relIndex, Subgroup.index_eq_card]
        exact inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      exact mul_ne_zero hram_ne hne hmatch)
    refine Finset.mem_image.mpr ⟨⟨c, hc_tw⟩, Finset.mem_attach _ _, ?_⟩
    exact hcN
  have hsum_cap_eq :
      ((quadRamCore F d 𝔫).relIndex (quadRamBaseSubgroup F d 𝔫) : ℂ)⁻¹ *
        ∑' c'' : ConjClasses (GL (Fin 2) F ⧸ Z_cap),
          baseOrbAt F k (quadRamModulus F d 𝔫) (quadRamConjAvg F d 𝔫 φ_F) c''.out.out =
      (Nat.card (Z_N ⧸ Z_cap.subgroupOf Z_N) : ℂ) *
        ((Z_m.relIndex Z_n : ℂ)⁻¹ *
          (Nat.card (quadZ0NormOne F d 𝔫 ⧸ (quadZ0Rel F d 𝔫).subgroupOf (quadZ0NormOne F d 𝔫)) : ℂ)) *
        ∑' c : Quotient (quadTwistedConjSetoid F d 𝔫), quadTwistedEllOrbitalTerm F d k 𝔫 φ_F₀ c := by
    rw [tsum_eq_sum (s := hsupp_cap.toFinset) (fun c'' hc'' ↦ by
        by_contra hne'; exact hc'' (hsupp_cap.mem_toFinset.mpr hne')),
      Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to hmaps]
    rw [tsum_eq_sum (s := hsupp_tw.toFinset) (fun c hc ↦ by
        by_contra hne'; exact hc (hsupp_tw.mem_toFinset.mpr hne'))]
    have hsum_S : ∑ cN ∈ S_range, ∑ c'' ∈ hsupp_cap.toFinset.filter (fun c'' ↦ ConjClasses.map π_N c'' = cN),
          ((quadRamCore F d 𝔫).relIndex (quadRamBaseSubgroup F d 𝔫) : ℂ)⁻¹ *
            baseOrbAt F k (quadRamModulus F d 𝔫) (quadRamConjAvg F d 𝔫 φ_F) c''.out.out =
        ∑ c ∈ hsupp_tw.toFinset,
          (Nat.card (Z_N ⧸ Z_cap.subgroupOf Z_N) : ℂ) *
            ((Z_m.relIndex Z_n : ℂ)⁻¹ *
              (Nat.card (quadZ0NormOne F d 𝔫 ⧸ (quadZ0Rel F d 𝔫).subgroupOf (quadZ0NormOne F d 𝔫)) : ℂ) *
              quadTwistedEllOrbitalTerm F d k 𝔫 φ_F₀ c) := by
      dsimp only [S_range]
      rw [Finset.sum_image]
      swap
      · intro a _ b _ h
        have hab : (⟨a.1, isTwistedRegularTIE_of_ne_zero F (by omega : 2 ≤ k) h2 hσ 𝔫 χ rep₀
              hv₀_dvd hv₀ hg₀ L (hsupp_tw.mem_toFinset.mp a.2)⟩ :
            {c // IsTwistedRegularTIE F d 𝔫 c}) =
            ⟨b.1, isTwistedRegularTIE_of_ne_zero F (by omega : 2 ≤ k) h2 hσ 𝔫 χ rep₀
              hv₀_dvd hv₀ hg₀ L (hsupp_tw.mem_toFinset.mp b.2)⟩ :=
          quadNormClassMap_injective F h2 hσ 𝔫 h
        exact Subtype.ext (Subtype.mk.inj hab)
      rw [← Finset.sum_attach hsupp_tw.toFinset]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      let hc_tie := isTwistedRegularTIE_of_ne_zero F (by omega : 2 ≤ k) h2 hσ 𝔫 χ rep₀
        hv₀_dvd hv₀ hg₀ L (hsupp_tw.mem_toFinset.mp c.2)
      let cN := quadNormClassMap F d 𝔫 ⟨c.1, hc_tie⟩
      obtain ⟨-, htr_cN, -⟩ := (quadNormClassMap_range_iff F hd h2 hσ 𝔫 cN).mp ⟨⟨c.1, hc_tie⟩, rfl⟩
      obtain ⟨hfin_fib, hcard_fib⟩ := card_conjClasses_fiber_of_trace_ne_zero (Z_sub := Z_cap) inf_le_left
        (quadCenterNormSub_le_gl2CenterUnits F d 𝔫) cN htr_cN
      have _ := hfin_fib
      let fib := hsupp_cap.toFinset.filter fun c'' ↦ ConjClasses.map π_N c'' = cN
      have hcard_fib' : fib.card = Nat.card (Z_N ⧸ Z_cap.subgroupOf Z_N) := by
        let e : fib ≃ {c'' : ConjClasses (GL (Fin 2) F ⧸ Z_cap) // ConjClasses.map π_N c'' = cN} :=
          { toFun := fun ⟨c'', hc''⟩ ↦ ⟨c'', (Finset.mem_filter.mp hc'').2⟩
            invFun := fun ⟨c'', hc''⟩ ↦ ⟨c'', Finset.mem_filter.mpr ⟨hsupp_cap.mem_toFinset.mpr (by
              have hm := baseOrbAt_norm_eq_twisted F hd hd8 h2 hσ hk_odd hk3 𝔫 hZ hsq hsplit_n χ rep₀
                hv₀ hg₀ L hc_tie c'' hc''
              have htw_ne := hsupp_tw.mem_toFinset.mp c.2
              have hr_ne : ((Z_m.relIndex Z_n : ℂ)⁻¹ *
                  (Nat.card (quadZ0NormOne F d 𝔫 ⧸ (quadZ0Rel F d 𝔫).subgroupOf (quadZ0NormOne F d 𝔫)) : ℂ)) *
                  quadTwistedEllOrbitalTerm F d k 𝔫 φ_F₀ c.1 ≠ 0 := by
                refine mul_ne_zero (mul_ne_zero (inv_ne_zero ?_) (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) htw_ne
                rw [Subgroup.relIndex, Subgroup.index_eq_card]
                exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
              rw [← hm] at hr_ne
              exact right_ne_zero_of_mul hr_ne), hc''⟩⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e, hcard_fib]
      rw [Finset.sum_congr rfl fun c'' hc'' ↦ baseOrbAt_norm_eq_twisted F hd hd8 h2 hσ hk_odd hk3 𝔫
          hZ hsq hsplit_n χ rep₀ hv₀ hg₀ L hc_tie c'' (Finset.mem_filter.mp hc'').2,
        Finset.sum_const, nsmul_eq_mul, hcard_fib']
    rw [hsum_S, ← Finset.mul_sum, ← Finset.mul_sum]
    exact (mul_assoc _ _ _).symm
  rw [hlift, mul_left_comm _ (Nat.card (Z_m ⧸ Z_cap.subgroupOf Z_m) : ℂ)⁻¹, hsum_cap_eq]
  have hidx : (Nat.card (Z_m ⧸ Z_cap.subgroupOf Z_m) : ℂ) * (Z_m.relIndex Z_n : ℂ) =
      (Nat.card (Z_N ⧸ Z_cap.subgroupOf Z_N) : ℂ) * (Nat.card (Z_n ⧸ Z_N.subgroupOf Z_n) : ℂ) := by
    have hm_n : Z_cap.relIndex Z_m * Z_m.relIndex Z_n = Z_cap.relIndex Z_n :=
      Subgroup.relIndex_mul_relIndex Z_cap Z_m Z_n inf_le_right (gl2CenterUnitsIn_ram_le F d 𝔫)
    have hN_n : Z_cap.relIndex Z_N * Z_N.relIndex Z_n = Z_cap.relIndex Z_n :=
      Subgroup.relIndex_mul_relIndex Z_cap Z_N Z_n inf_le_left (quadCenterNormSub_le_Z F d 𝔫)
    have hnat : Nat.card (Z_m ⧸ Z_cap.subgroupOf Z_m) * Z_m.relIndex Z_n =
        Nat.card (Z_N ⧸ Z_cap.subgroupOf Z_N) * Nat.card (Z_n ⧸ Z_N.subgroupOf Z_n) := by
      rw [← Subgroup.index_eq_card (Z_cap.subgroupOf Z_m), ← Subgroup.relIndex, hm_n, ← hN_n]
      simp only [Subgroup.relIndex, Subgroup.index_eq_card]
    exact_mod_cast hnat
  have h1ne : (Nat.card (Z_m ⧸ Z_cap.subgroupOf Z_m) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h2ne : (Z_m.relIndex Z_n : ℂ) ≠ 0 := by
    rw [Subgroup.relIndex, Subgroup.index_eq_card]
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h3ne : (Nat.card (Z_n ⧸ Z_N.subgroupOf Z_n) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hconst : (Nat.card (Z_m ⧸ Z_cap.subgroupOf Z_m) : ℂ)⁻¹ *
      ((Nat.card (Z_N ⧸ Z_cap.subgroupOf Z_N) : ℂ) *
        ((Z_m.relIndex Z_n : ℂ)⁻¹ *
          (Nat.card (quadZ0NormOne F d 𝔫 ⧸ (quadZ0Rel F d 𝔫).subgroupOf (quadZ0NormOne F d 𝔫)) : ℂ))) = c_bc := by
    dsimp only [c_bc]
    field_simp [h1ne, h2ne, h3ne]
    linear_combination -(Nat.card (quadZ0NormOne F d 𝔫 ⧸ (quadZ0Rel F d 𝔫).subgroupOf (quadZ0NormOne F d 𝔫)) : ℂ) * hidx
  rw [← mul_assoc, hconst]

end ClassSumMatch

end Lib.HilbertGalois
