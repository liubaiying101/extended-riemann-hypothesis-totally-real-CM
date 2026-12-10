module

public import Lib.ClassField.HeckeL.EulerProduct
public import Lib.ClassField.Local.ArtinMap
public import Lib.HilbertGalois.Carayol.CarayolRealSplitting
public import Lib.HilbertGalois.Carayol.ExistsCarayolHodgeTate
import Lib.HilbertGalois.Carayol.CarayolAdelicLatticeBase
import TauCeti.FieldTheory.IntermediateField.ScalarTower
import TauCeti.FieldTheory.IsSepClosed
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# CM Star-Conjugate Hecke Character & `inducedPrime` Sheet Dichotomy

1. `cmStarAlgHeckeChar`, `cmStarAlgHeckeChar_unramified`, `cmStarAlgHeckeChar_apply_uniformizer`:
   star-conjugate character `x ↦ χ (star x)` evaluating to `χ (locIdele (star w) ϖ_{star w})`
   at unramified places `w`.
2. `cmCompositum_emb_eq_or_conj` & `cmCompositum_inducedPrime_cmEmbAt_dichotomy`: when
   `New.chiK d ℓ = 1` and `wE ∣ ℓ`, all complex embeddings inducing `wE` lie in the same CM-type
   sheet (`cmEmbAt` or `starRingEnd ℂ ∘ cmEmbAt`).
-/

@[expose] public section

noncomputable section

open NumberField
open scoped NumberField Classical

namespace Lib.HilbertGalois.Carayol

section StarCharacter

/-- Star-conjugate algebraic Hecke character `χ_star(x) = χ(star x)` on a CM field `E`. -/
def cmStarAlgHeckeChar {E : Type} [Field E] [NumberField E] [IsCMField E]
    (χ : New.AlgHeckeChar E) : New.AlgHeckeChar E :=
  let starU : (New.𝔸f E)ˣ →* (New.𝔸f E)ˣ := Units.map (starRingAut : New.𝔸f E ≃+* New.𝔸f E).toMonoidHom
  ⟨(χ.val.1.comp starU, Multiplicative.ofAdd (fun σ : E →+* ℂ ↦ χ.val.2.toAdd ((starRingEnd ℂ).comp σ))), by
    have hcont : Continuous starU := Units.isInducing_embedProduct.continuous_iff.mpr <|
      ((continuous_star.comp (continuous_fst.comp Units.isInducing_embedProduct.continuous)).prodMk
        (MulOpposite.continuous_op.comp (continuous_star.comp (MulOpposite.continuous_unop.comp
          (continuous_snd.comp Units.isInducing_embedProduct.continuous)))))
    refine ⟨χ.property.1.preimage hcont, fun e ↦ ?_⟩
    have hpr : starU (New.principalIdele e) = New.principalIdele (star e) := Units.ext <| by
      change star (algebraMap E (New.𝔸f E) e.val) = algebraMap E (New.𝔸f E) (star e.val)
      exact New.star_algebraMap_finAdele e.val
    change (χ.val.1 (starU (New.principalIdele e)) : ℂ) = _
    rw [hpr, χ.property.2 (star e)]
    let invE : (E →+* ℂ) ≃ (E →+* ℂ) :=
      { toFun := (starRingEnd ℂ).comp, invFun := (starRingEnd ℂ).comp
        left_inv := fun σ ↦ RingHom.ext fun x ↦ by simp
        right_inv := fun σ ↦ RingHom.ext fun x ↦ by simp }
    rw [← Equiv.prod_comp invE]
    exact Finset.prod_congr rfl fun σ _ ↦ by
      have h1 : (invE σ) (star e).val = σ e.val := by
        change (starRingEnd ℂ) (σ (star e.val)) = σ e.val
        rw [New.map_star_complex]; exact star_star (σ e.val)
      rw [h1]; rfl⟩

private lemma starU_locIdele {E : Type} [Field E] [NumberField E] [IsCMField E]
    (w : New.FinPlace E) (u : (New.LocField w)ˣ) :
    Units.map (starRingAut : New.𝔸f E ≃+* New.𝔸f E).toMonoidHom (New.locIdele w u) =
      New.locIdele (star w) (Units.map (New.conjLoc (rfl : star w = star w)).toMonoidHom u) := by
  have haux {w₀ : New.FinPlace E} (hw₀ : w₀ = w) (hstar : star w₀ = star w) :
      New.conjLoc hstar ((New.locIdele w u).val w₀) = New.conjLoc (rfl : star w = star w) u.val := by
    subst hw₀; rw [New.locIdele_apply_self]
  apply Units.ext; ext1 w'
  change (star (New.locIdele w u).val) w' = _
  rw [New.finAdele_star_apply]
  by_cases h : w' = star w
  · subst h; rw [New.locIdele_apply_self]
    exact haux (star_star w) (star_star (star w))
  · rw [New.locIdele_apply_of_ne h]
    have hne : star w' ≠ w := fun heq ↦ h (by rw [← heq, star_star])
    rw [New.locIdele_apply_of_ne hne, map_one]

theorem cmStarAlgHeckeChar_unramified {E : Type} [Field E] [NumberField E] [IsCMField E]
    (χ : New.AlgHeckeChar E) {w : New.FinPlace E}
    (hunr : New.CharUnramifiedAt χ.val.1 (star w)) :
    New.CharUnramifiedAt (cmStarAlgHeckeChar χ).val.1 w := by
  intro u hu
  change χ.val.1 (Units.map (starRingAut : New.𝔸f E ≃+* New.𝔸f E).toMonoidHom (New.locIdele w u)) = 1
  rw [starU_locIdele]
  exact hunr _ (by simpa [New.v_conjLoc] using hu)

theorem cmStarAlgHeckeChar_apply_uniformizer {E : Type} [Field E] [NumberField E] [IsCMField E]
    (χ : New.AlgHeckeChar E) {w : New.FinPlace E}
    (hunr : New.CharUnramifiedAt χ.val.1 (star w)) :
    (cmStarAlgHeckeChar χ).val.1 (New.locIdele w (New.uniformizer w)) =
      χ.val.1 (New.locIdele (star w) (New.uniformizer (star w))) := by
  let u' : (New.LocField (star w))ˣ :=
    Units.map (New.conjLoc (rfl : star w = star w)).toMonoidHom (New.uniformizer w)
  change χ.val.1 (Units.map (starRingAut : New.𝔸f E ≃+* New.𝔸f E).toMonoidHom
    (New.locIdele w (New.uniformizer w))) = _
  rw [starU_locIdele]
  have hv_eq : Valued.v (u' * (New.uniformizer (star w))⁻¹).val = 1 := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀,
      show Valued.v u'.val = Valued.v (New.uniformizer w).val from New.v_conjLoc rfl _,
      New.v_uniformizer, New.v_uniformizer, mul_inv_cancel₀ WithZero.exp_ne_zero]
  have h1 := hunr (u' * (New.uniformizer (star w))⁻¹) hv_eq
  rw [map_mul, map_inv, map_mul, map_inv] at h1
  exact mul_inv_eq_one.mp h1

end StarCharacter

section InducedPrimeDichotomy

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Every complex embedding of `cmCompositum F d` is `cmEmbAt F d τ` or its complex conjugate. -/
theorem cmCompositum_emb_eq_or_conj {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (σ : cmCompositum F d →+* ℂ) :
    let τ := InfinitePlace.mk (σ.comp (algebraMap F (cmCompositum F d)))
    σ = cmEmbAt F d τ ∨ σ = (starRingEnd ℂ).comp (cmEmbAt F d τ) := by
  let E := cmCompositum F d
  let τ : InfinitePlace F := InfinitePlace.mk (σ.comp (algebraMap F E))
  have hF_eq : ∀ c : F, σ (algebraMap F E c) = cmEmbAt F d τ (algebraMap F E c) := by
    intro c
    have hreal : InfinitePlace.IsReal τ := IsTotallyReal.isReal τ
    have hbase : τ.embedding c = (HilbertModularForms.realEmb τ c : ℂ) := by
      rw [HilbertModularForms.realEmb, InfinitePlace.embedding_of_isReal_apply]
    rw [(cmEmbAt_spec d τ).1, ← hbase]
    rcases InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding τ) with h | h
    · exact (congrFun (congrArg DFunLike.coe h) c).symm
    · have hself : ComplexEmbedding.conjugate τ.embedding = τ.embedding := RingHom.ext fun x ↦ by
        change starRingEnd ℂ (τ.embedding x) = _
        rw [← InfinitePlace.embedding_of_isReal_apply hreal x, Complex.conj_ofReal]
      exact (congrFun (congrArg DFunLike.coe (hself.symm.trans h)) c).symm
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (by have := Fact.out (p := d % 4 = 3); omega)
  have hsq : (σ (sqrtNegDGen F d)) ^ 2 = (Complex.I * (Real.sqrt d : ℂ)) ^ 2 := by
    rw [← map_pow, sqrtNegDGen_sq, map_neg, map_natCast, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt hd.le, Complex.ofReal_natCast]; ring
  have hcm_gen : cmEmbAt F d τ (sqrtNegDGen F d) = Complex.I * (Real.sqrt d : ℂ) := (cmEmbAt_spec d τ).2.1
  have hdecomp (x : E) : ∃ a b : F, x = algebraMap F E a + algebraMap F E b * sqrtNegDGen F d := by
    have hs_ne : sqrtNegDGen F d ≠ 0 := fun h ↦
      (Nat.cast_ne_zero.mpr (by have := Fact.out (p := d % 4 = 3); omega) : (d : E) ≠ 0)
        (neg_eq_zero.mp (by simpa [h] using (sqrtNegDGen_sq F d).symm))
    obtain ⟨hre, him⟩ := cmPart_spec (F := F) d x
    refine ⟨cmRealPart d x, cmImagPart d x, ?_⟩
    rw [hre, him]; field_simp [hs_ne]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hgen | hgen
  · left; refine RingHom.ext fun x ↦ ?_
    obtain ⟨a, b, rfl⟩ := hdecomp x
    change σ _ = cmEmbAt F d τ _
    simp only [map_add, map_mul, hF_eq, hgen, hcm_gen]
  · right; refine RingHom.ext fun x ↦ ?_
    obtain ⟨a, b, rfl⟩ := hdecomp x
    have hFc (c : F) : (starRingEnd ℂ) (cmEmbAt F d τ (algebraMap F E c)) = cmEmbAt F d τ (algebraMap F E c) := by
      rw [(cmEmbAt_spec d τ).1, Complex.conj_ofReal]
    have hgc : (starRingEnd ℂ) (cmEmbAt F d τ (sqrtNegDGen F d)) = -(Complex.I * (Real.sqrt d : ℂ)) := by
      rw [hcm_gen, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    change σ _ = ((starRingEnd ℂ).comp (cmEmbAt F d τ)) _
    simp only [RingHom.comp_apply, map_add, map_mul, hF_eq, hFc, hgen, hgc]

/-- When `New.chiK d ℓ = 1` (`d ≡ 7 mod 8` prime) and `wE ∣ ℓ` in `E_d = F(√-d)`, all complex
embeddings inducing `wE` lie in the SAME CM-type sheet (`cmEmbAt` or `starRingEnd ℂ ∘ cmEmbAt`). -/
theorem cmCompositum_inducedPrime_cmEmbAt_dichotomy {ℓ d : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (hchi : New.chiK d ℓ = 1) {wE : New.FinPlace (cmCompositum F d)}
    (hℓ : (ℓ : 𝓞 (cmCompositum F d)) ∈ wE.asIdeal) :
    (∀ σ : cmCompositum F d →+* ℂ, New.inducedPrime (p := ℓ) σ = wE →
        ∃ τ : InfinitePlace F, σ = cmEmbAt F d τ) ∨
      (∀ σ : cmCompositum F d →+* ℂ, New.inducedPrime (p := ℓ) σ = wE →
        ∃ τ : InfinitePlace F, σ = (starRingEnd ℂ).comp (cmEmbAt F d τ)) := by
  let E := cmCompositum F d
  let : Algebra (New.QuadField d) E := (quadFieldToCompositum F d).toAlgebra
  let j : New.QuadField d →+* E := (quadFieldToCompositum F d).toRingHom
  let v₀ : New.FinPlace (New.QuadField d) := wE.below (New.QuadField d)
  have hv₀_ℓ : (ℓ : 𝓞 (New.QuadField d)) ∈ v₀.asIdeal := by simpa [v₀, New.FinPlace.below] using hℓ
  obtain ⟨u₁, u₂, hu_ne, hu_star, hu₁_ℓ, hu₁_q, hu₂_q⟩ := quadField_splits_of_chiK_eq_one (d := d) (p := ℓ) hchi
  have hu₂_ℓ : (ℓ : 𝓞 (New.QuadField d)) ∈ u₂.asIdeal := by
    rw [← hu_star]; exact New.mem_star_place.mpr (by simpa using hu₁_ℓ)
  have hv₀_ne_star : v₀ ≠ star v₀ := by
    have hsup : u₁.asIdeal ⊔ u₂.asIdeal = ⊤ :=
      u₁.isMaximal.coprime_of_ne u₂.isMaximal (fun h ↦ hu_ne (IsDedekindDomain.HeightOneSpectrum.ext h))
    have hspan_le : Ideal.span {(ℓ : 𝓞 (New.QuadField d))} ≤ u₁.asIdeal * u₂.asIdeal := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (show (1 : 𝓞 (New.QuadField d)) ∈ u₁.asIdeal ⊔ u₂.asIdeal by rw [hsup]; trivial)
      rw [show (ℓ : 𝓞 (New.QuadField d)) = a * ℓ + ℓ * b by linear_combination -(ℓ : 𝓞 (New.QuadField d)) * hab]
      exact Ideal.add_mem _ (Ideal.mul_mem_mul ha hu₂_ℓ) (Ideal.mul_mem_mul hu₁_ℓ hb)
    have hnorm_eq : Ideal.absNorm (u₁.asIdeal * u₂.asIdeal) = Ideal.absNorm (Ideal.span {(ℓ : 𝓞 (New.QuadField d))}) := by
      rw [map_mul, Ideal.absNorm_span_singleton, Algebra.norm_natCast, NumberField.RingOfIntegers.rank,
        New.QuadField.finrank_eq_two d, Int.natAbs_pow, Int.natAbs_natCast, sq]
      exact congrArg₂ (· * ·) hu₁_q hu₂_q
    have hmul_eq : u₁.asIdeal * u₂.asIdeal = Ideal.span {(ℓ : 𝓞 (New.QuadField d))} := by
      obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hspan_le
      have hne0 : Ideal.absNorm (u₁.asIdeal * u₂.asIdeal) ≠ 0 := by
        rw [hnorm_eq, Ideal.absNorm_span_singleton, Algebra.norm_natCast, NumberField.RingOfIntegers.rank,
          New.QuadField.finrank_eq_two d, Int.natAbs_pow, Int.natAbs_natCast]
        exact pow_ne_zero 2 (Fact.out : ℓ.Prime).ne_zero
      have hJ1 : Ideal.absNorm J = 1 := mul_left_cancel₀ hne0 <| by
        rw [← map_mul, ← hJ, hnorm_eq, mul_one]
      rw [hJ, Ideal.absNorm_eq_one_iff.mp hJ1, Ideal.mul_top]
    have hdvd : u₁.asIdeal * u₂.asIdeal ≤ v₀.asIdeal :=
      hmul_eq ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv₀_ℓ)
    rcases v₀.isPrime.mul_le.mp hdvd with h1 | h2
    · have heq : v₀ = u₁ := IsDedekindDomain.HeightOneSpectrum.ext (u₁.isMaximal.eq_of_le v₀.isPrime.ne_top h1).symm
      rw [heq, hu_star]; exact hu_ne
    · have heq : v₀ = u₂ := IsDedekindDomain.HeightOneSpectrum.ext (u₂.isMaximal.eq_of_le v₀.isPrime.ne_top h2).symm
      rw [heq, ← hu_star, star_star]; rw [← hu_star] at hu_ne; exact hu_ne.symm
  have hcomp_ind (σ : E →+* ℂ) (hσ : New.inducedPrime (p := ℓ) σ = wE) :
      New.inducedPrime (p := ℓ) (σ.comp j) = v₀ := by
    ext x
    have h1 : x ∈ (New.inducedPrime (p := ℓ) (σ.comp j)).asIdeal ↔
        ‖New.ιℓ ((σ.comp j) (x : New.QuadField d))‖ < 1 := New.mem_placeOfEmb _ _
    have h2 : x ∈ v₀.asIdeal ↔ ‖New.ιℓ (σ (j (x : New.QuadField d)))‖ < 1 := by
      change algebraMap (𝓞 (New.QuadField d)) (𝓞 E) x ∈ wE.asIdeal ↔ _
      rw [← hσ, New.mem_placeOfEmb]; rfl
    exact h1.trans h2.symm
  have hcm_j (τ : InfinitePlace F) : (cmEmbAt F d τ).comp j = (New.QuadField d).val.toRingHom := by
    let pb := IntermediateField.adjoin.powerBasis (New.QuadField.isIntegral_I_mul_sqrt d)
    have hgen_eq : j pb.gen = sqrtNegDGen F d := by
      change (New.QuadField.embOfSqrt d (sqrtNegDGen_sq F d)) pb.gen = sqrtNegDGen F d
      exact pb.lift_gen _ _
    have halg : ((cmEmbAt F d τ).comp j).toRatAlgHom = (New.QuadField d).val :=
      pb.algHom_ext <| by
        change cmEmbAt F d τ (j pb.gen) = Complex.I * (Real.sqrt d : ℂ)
        rw [hgen_eq, (cmEmbAt_spec d τ).2.1]
    exact congrArg AlgHom.toRingHom halg
  by_contra hnot; push Not at hnot
  obtain ⟨⟨σ₁, hσ₁, h1⟩, ⟨σ₂, hσ₂, h2⟩⟩ := hnot
  rcases cmCompositum_emb_eq_or_conj σ₁ with hσ₁_cm | hσ₁_cj
  · exact h1 _ hσ₁_cm
  · rcases cmCompositum_emb_eq_or_conj σ₂ with hσ₂_cm | hσ₂_cj
    · have h_eq1 : v₀ = New.inducedPrime (p := ℓ) ((New.QuadField d).val.toRingHom) := by
        rw [← hcomp_ind σ₂ hσ₂, hσ₂_cm, hcm_j]
      have h_eq2 : v₀ = star (New.inducedPrime (p := ℓ) ((New.QuadField d).val.toRingHom)) := by
        rw [← hcomp_ind σ₁ hσ₁, hσ₁_cj, RingHom.comp_assoc, hcm_j]
        have hst : (starRingEnd ℂ).comp (New.QuadField d).val.toRingHom =
            (New.QuadField d).val.toRingHom.comp (starRingAut : New.QuadField d ≃+* New.QuadField d).toRingHom :=
          RingHom.ext fun x ↦ (New.map_star_complex (New.QuadField d).val.toRingHom x).symm
        rw [hst]
        exact New.placeOfEmb_comp_star (New.ιℓ.toRingHom.comp (New.QuadField d).val.toRingHom)
      exact hv₀_ne_star (h_eq2.trans (congrArg star h_eq1.symm))
    · exact h2 _ hσ₂_cj

/-- If `chiK d ℓ = 1`, `A` lies over `wE₁ = New.inducedPrime (cmEmbAt F d τ₀)`, and `r` has
`HasJumpsAtEmb r A (cmEmbAt F d τ₀) J`, then `JumpsRelAt r A OccursIn` holds for the `F`-restriction
`fun σ : E →+* ℂ ↦ if σ.comp (algebraMap F E) = τ₀.embedding then J else 0`. -/
theorem cmCompositum_occursIn_restrict_of_hasJumpsAtEmb {ℓ d : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (hchi : New.chiK d ℓ = 1) (τ₀ : InfinitePlace F)
    {r : New.GalRep ℓ (cmCompositum F d) (Fin 2)} {A : New.ClosurePlace}
    (hA : New.IsPlaceOver A (New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀)))
    {J : Multiset ℤ} (hJ : HasJumpsAtEmb r A (cmEmbAt F d τ₀) J) :
    New.GaloisRep.JumpsRelAt r A New.GaloisRep.OccursIn
      (fun σ : cmCompositum F d →+* ℂ ↦
        if σ.comp (algebraMap F (cmCompositum F d)) = τ₀.embedding then J else 0) := by
  let E := cmCompositum F d
  let wE₁ := New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀)
  have hℓE : (ℓ : 𝓞 E) ∈ wE₁.asIdeal :=
    New.natCast_mem_placeOfEmb (p := ℓ) (New.ιℓ.toRingHom.comp (cmEmbAt F d τ₀))
  intro L γ g hg u hu
  by_cases hres : (RingHom.comp New.ιℓ.symm
      (RingHom.comp ↑g⁻¹ (L.e.comp (algebraMap E New.Ω)) : E →+* PadicAlgCl ℓ)).comp
      (algebraMap F E) = τ₀.embedding
  · have hwE₁ : wE₁ = New.placeOfEmb (L.e.comp (algebraMap E New.Ω)) :=
      hA.unique (by simpa [L.inducesPlace.1.1] using New.isPlaceOver_placeOfEmb L.e)
    let σ : E →+* ℂ := RingHom.comp New.ιℓ.symm
      (RingHom.comp ↑g⁻¹ (L.e.comp (algebraMap E New.Ω)) : E →+* PadicAlgCl ℓ)
    have hσ_w : New.inducedPrime (p := ℓ) σ = wE₁ := by
      ext x; simp [σ, hwE₁]
    have hσ_cm : σ = cmEmbAt F d τ₀ := by
      rcases cmCompositum_inducedPrime_cmEmbAt_dichotomy (F := F) hchi hℓE with hs | hs
      · obtain ⟨τ, hτ⟩ := hs σ hσ_w
        have hτ_emb : τ.embedding = τ₀.embedding := by
          ext c
          have hc := congrFun (congrArg DFunLike.coe hres) c
          change σ (algebraMap F E c) = τ₀.embedding c at hc
          rw [hτ] at hc
          have hreal : InfinitePlace.IsReal τ := NumberField.IsTotallyReal.isReal τ
          have hc' : cmEmbAt F d τ (algebraMap F E c) = τ.embedding c := by
            simpa [HilbertModularForms.realEmb, InfinitePlace.embedding_of_isReal_apply hreal] using
              (cmEmbAt_spec (F := F) d τ).1 c
          exact hc'.symm.trans hc
        have hτ_eq : τ = τ₀ := by
          rw [← InfinitePlace.mk_embedding τ, ← InfinitePlace.mk_embedding τ₀, hτ_emb]
        rw [hτ, hτ_eq]
      · obtain ⟨τ', hτ'⟩ := hs (cmEmbAt F d τ₀) rfl
        exfalso
        have hgen := congrArg (fun φ : E →+* ℂ ↦ (φ (sqrtNegDGen F d)).im) hτ'
        have h1 : (cmEmbAt F d τ₀ (sqrtNegDGen F d)).im = Real.sqrt d := by
          rw [(cmEmbAt_spec d τ₀).2.1]; simp
        have h2 : (((starRingEnd ℂ).comp (cmEmbAt F d τ')) (sqrtNegDGen F d)).im = -Real.sqrt d := by
          change (star (cmEmbAt F d τ' (sqrtNegDGen F d))).im = -Real.sqrt d
          rw [(cmEmbAt_spec d τ').2.1]; simp
        have hd : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr
          (Nat.cast_pos.mpr (Fact.out : d.Prime).pos)
        linarith
    have hu' : Multiset.count u J ≠ 0 := by simpa [E, hres] using hu
    rw [← hJ hg hσ_cm u]
    exact hu'
  · simp [E, hres] at hu

/-- Transport `HasJumpsAtEmb` from `ρE` at `A₁ ∣ New.inducedPrime (cmEmbAt F d τ₀)` to `R` at
any `A ∣ u` (`New.inducedPrime τ₀.embedding = u`) across `GL₂`-conjugacy and Galois transitivity. -/
theorem hasJumpsAtEmb_of_cmCompositum_conj {ℓ d k : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (hk : 2 ≤ k) (hchi : New.chiK d ℓ = 1) {τ₀ : InfinitePlace F}
    {R : New.GalRep ℓ F (Fin 2)} {ρE : New.GalRep ℓ (cmCompositum F d) (Fin 2)}
    (φ : Gal(New.Ω / cmCompositum F d) →* Gal(New.Ω / F))
    (hφ : ∀ (g : Gal(New.Ω / cmCompositum F d)) (x : New.Ω), φ g x = g x)
    {Q : GL (Fin 2) (PadicAlgCl ℓ)}
    (hconj : ∀ g : Gal(New.Ω / cmCompositum F d), (ρE g).val * Q.val = Q.val * (R (φ g)).val)
    {u : New.FinPlace F} (hu_ind : New.inducedPrime (p := ℓ) τ₀.embedding = u)
    {A : New.ClosurePlace} (hA : New.IsPlaceOver A u)
    (hR_good : New.GaloisRep.IsGoodAt R A)
    {A₁ : New.ClosurePlace}
    (hA₁ : New.IsPlaceOver A₁ (New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀)))
    (hjumps₁ : HasJumpsAtEmb ρE A₁ (cmEmbAt F d τ₀) ({0, (k : ℤ) - 1} : Multiset ℤ)) :
    HasJumpsAtEmb R A τ₀.embedding ({0, (k : ℤ) - 1} : Multiset ℤ) := by
  let wE₁ := New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀)
  have hwE₁_bel : wE₁.below F = u := by
    ext x
    change algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) x ∈ wE₁.asIdeal ↔ x ∈ u.asIdeal
    rw [← hu_ind, New.mem_placeOfEmb, New.mem_placeOfEmb]
    have hreal : InfinitePlace.IsReal τ₀ := NumberField.IsTotallyReal.isReal τ₀
    have hc : cmEmbAt F d τ₀ (algebraMap F (cmCompositum F d) (x : F)) = τ₀.embedding (x : F) := by
      simpa [HilbertModularForms.realEmb, InfinitePlace.embedding_of_isReal_apply hreal] using
        (cmEmbAt_spec (F := F) d τ₀).1 (x : F)
    change ‖New.ιℓ (cmEmbAt F d τ₀ (algebraMap F (cmCompositum F d) (x : F)))‖ < 1 ↔ _
    rw [hc]; rfl
  have hA₁_u : New.IsPlaceOver A₁ u := fun x ↦ by
    have h1 := hA₁ (RingOfIntegers.mapRingHom (algebraMap F (cmCompositum F d)) x)
    rw [← hwE₁_bel]
    exact h1
  obtain ⟨γ, hγ⟩ := hA.exists_smul Gal(New.Ω/F) hA₁_u
  have hA₁_eq : A.comap (γ⁻¹.toRingEquiv : New.Ω →+* New.Ω) = A₁ :=
    (ValuationSubring.pointwise_smul_eq_comap γ A).symm.trans hγ
  have h_occ_E := cmCompositum_occursIn_restrict_of_hasJumpsAtEmb hchi τ₀ hA₁ hjumps₁
  have h_occ_A₁ : New.GaloisRep.JumpsRelAt R A₁ New.GaloisRep.OccursIn
      (fun τ : F →+* ℂ ↦ if τ = τ₀.embedding then ({0, (k : ℤ) - 1} : Multiset ℤ) else 0) := by
    refine New.GaloisRep.jumpsRelAt_of_retract (RingEquiv.refl New.Ω) (algebraMap F (cmCompositum F d))
      (fun x ↦ (IsScalarTower.algebraMap_apply F (cmCompositum F d) New.Ω x).symm) hφ Filter.univ_mem
      (fun g _ ↦ hconj g) Q.inv_val Q.val_inv ?_
    rw [show ValuationSubring.comap A₁ (↑(RingEquiv.refl New.Ω) : New.Ω →+* New.Ω) = A₁ from by ext; rfl]
    exact h_occ_E
  let ψ : Gal(New.Ω/F) →* Gal(New.Ω/F) :=
    { toFun := fun g ↦ γ⁻¹ * g * γ
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by simp [mul_assoc] }
  have hψ : ∀ (g : Gal(New.Ω/F)) (x : New.Ω),
      ψ g (γ⁻¹.toRingEquiv x) = γ⁻¹.toRingEquiv (g x) := fun g x ↦ by
    change (γ⁻¹ * g * γ) (γ⁻¹ x) = γ⁻¹ (g x)
    simp [AlgEquiv.mul_apply]
  have hcomm : ∀ g ∈ (Set.univ : Set Gal(New.Ω/F)),
      (R g).val * (R γ).val = (R γ).val * (R (ψ g)).val := fun g _ ↦ by
    rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul]
    congr 2; simp [ψ, mul_assoc]
  have h_occ_A := New.GaloisRep.jumpsRelAt_of_retract γ⁻¹.toRingEquiv (RingHom.id F)
    (fun x ↦ by simp) hψ Filter.univ_mem hcomm
    (P' := (R γ⁻¹).val) (P := (R γ).val)
    (by rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one])
    (by rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one])
    (by rw [hA₁_eq]; simpa only [RingHom.comp_id] using h_occ_A₁)
  exact carayol_hasJumpsAtEmb_of_occursIn_fin2 hR_good hk τ₀.embedding h_occ_A

end InducedPrimeDichotomy

end Lib.HilbertGalois.Carayol
