module

public import Lib.HilbertGalois.Carayol.CarayolSimilEtaUntwist
import Lib.HilbertGalois.Carayol.CarayolOddRankGlue
import Lib.HilbertGalois.Carayol.CarayolSplitSimilHecke
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Galois Conjugation of `CarayolPartialGalRepData` Across `star` on `cmCompositum F d`

Proves `carayolPartialGalRep_conj_star`: conjugating a `CarayolPartialGalRepData` by a lift
`c₀ ∈ Gal(New.Ω / F)` of `starRingEnd (cmCompositum F d)` yields a new `CarayolPartialGalRepData`
that swaps `w₀ ↔ star w₀` while preserving `IsGoodAt` and `PolyKillsAt` at `A ∣ star w₀`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix Polynomial
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section GaloisStarConjugation

private lemma mem_comap_lt_one_iff (c : New.Ω ≃+* New.Ω) {A : New.ClosurePlace} {x : New.Ω} :
    (A.comap c.toRingHom).valuation x < 1 ↔ A.valuation (c x) < 1 := by
  by_cases hx : x ∈ A.comap c.toRingHom
  · have hcx : c x ∈ A := hx
    rw [← ValuationSubring.valuation_lt_one_iff (A := A.comap c.toRingHom) ⟨x, hx⟩,
      ← ValuationSubring.valuation_lt_one_iff (A := A) ⟨c x, hcx⟩]
    change ¬ IsUnit (⟨x, hx⟩ : A.comap c.toRingHom) ↔ ¬ IsUnit (⟨c x, hcx⟩ : A)
    simp only [isUnit_iff_exists_inv]
    constructor
    · intro h ⟨⟨u, hu⟩, hmul⟩
      refine h ⟨⟨c.symm u, by change c (c.symm u) ∈ A; simpa using hu⟩, Subtype.ext ?_⟩
      apply c.injective
      change c (x * c.symm u) = c 1
      rw [map_mul, c.apply_symm_apply, map_one]
      exact congrArg Subtype.val hmul
    · intro h ⟨⟨u, hu⟩, hmul⟩
      refine h ⟨⟨c u, hu⟩, Subtype.ext ?_⟩
      change c x * c u = 1
      rw [← map_mul, show x * u = 1 from congrArg Subtype.val hmul, map_one]
  · have hcx : c x ∉ A := hx
    have h1 : ¬ (A.comap c.toRingHom).valuation x < 1 := fun hlt ↦
      hx ((ValuationSubring.valuation_le_one_iff (A.comap c.toRingHom) x).mp hlt.le)
    have h2 : ¬ A.valuation (c x) < 1 := fun hlt ↦
      hcx ((ValuationSubring.valuation_le_one_iff A (c x)).mp hlt.le)
    exact iff_of_false h1 h2

private lemma mem_comap_eq_one_iff (c : New.Ω ≃+* New.Ω) {A : New.ClosurePlace} {x : New.Ω} :
    (A.comap c.toRingHom).valuation x = 1 ↔ A.valuation (c x) = 1 := by
  have hle : (A.comap c.toRingHom).valuation x ≤ 1 ↔ A.valuation (c x) ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff]; rfl
  rw [eq_iff_le_not_lt, eq_iff_le_not_lt, hle, mem_comap_lt_one_iff c]

private lemma mem_decomp_comap_iff {E : Type} [Field E] [NumberField E] [Algebra E New.Ω]
    (c : New.Ω ≃+* New.Ω) {φ : Gal(New.Ω/E) ≃* Gal(New.Ω/E)}
    (hφ : ∀ (g : Gal(New.Ω/E)) (x : New.Ω), φ g (c x) = c (g x))
    {A : New.ClosurePlace} (g : Gal(New.Ω/E)) :
    φ g ∈ New.decompGroup Gal(New.Ω/E) A ↔ g ∈ New.decompGroup Gal(New.Ω/E) (A.comap c.toRingHom) := by
  simp only [New.mem_decompGroup_iff, AlgEquiv.smul_def]
  constructor
  · intro hg x; change c (g x) ∈ A ↔ c x ∈ A; rw [← hφ g x]; exact hg (c x)
  · intro hg y; have h := hg (c.symm y); change c (g (c.symm y)) ∈ A ↔ c (c.symm y) ∈ A at h
    rw [← hφ g (c.symm y), c.apply_symm_apply] at h; exact h

private lemma isGoodAt_of_galoisConj {ℓ : ℕ} [New.ThePrime ℓ]
    {E : Type} [Field E] [NumberField E] [Algebra E New.Ω]
    (c : New.Ω ≃+* New.Ω) {φ : Gal(New.Ω/E) ≃* Gal(New.Ω/E)}
    (hφ : ∀ (g : Gal(New.Ω/E)) (x : New.Ω), φ g (c x) = c (g x))
    {r' : New.GalRep ℓ E (Fin 2)} {A : New.ClosurePlace}
    (hgood : New.GaloisRep.IsGoodAt r' (A.comap c.toRingHom)) :
    New.GaloisRep.IsGoodAt (r'.comp φ.symm.toMonoidHom) A := by
  let A' := A.comap c.toRingHom
  let r : New.GalRep ℓ E (Fin 2) := r'.comp φ.symm.toMonoidHom
  have hmem_dec := mem_decomp_comap_iff c hφ (A := A)
  refine ⟨fun hℓ s hs ↦ ?_, ?_⟩
  · have hℓ' : A'.valuation ℓ = 1 := (mem_comap_eq_one_iff c).mpr (by simpa using hℓ)
    let s' := φ.symm s
    have hs'_eq : φ s' = s := φ.apply_symm_apply s
    have hs'_dec : s' ∈ New.decompGroup Gal(New.Ω/E) A' := (hmem_dec s').mp (hs'_eq ▸ hs.mem_decompGroup)
    have hs'_in : s' ∈ New.inertiaGroup Gal(New.Ω/E) A' := ⟨hs'_dec, fun x hx ↦ by
      have hcx : A.valuation (c x) ≤ 1 := (ValuationSubring.valuation_le_one_iff A (c x)).mpr
        ((ValuationSubring.valuation_le_one_iff A' x).mp hx)
      rw [mem_comap_lt_one_iff c]
      have h1 : c (s' • x - x) = s • (c x) - c x := by
        rw [map_sub]; change c (s' x) - c x = s (c x) - c x; rw [← hφ s' x, hs'_eq]
      rw [pow_one, h1]; simpa [pow_one] using hs.valuation_sub_pow_lt_one hcx⟩
    exact hgood.1 hℓ' s' hs'_in
  · intro L
    obtain ⟨⟨h_comap, h_eq_L⟩, -⟩ := L.inducesPlace
    have h_comap' : (New.intQpBar ℓ).comap (L.e.comp c.toRingHom) = A' := by
      ext x; exact iff_of_eq (congrArg (c x ∈ ·) h_comap)
    obtain ⟨j', hj'⟩ := New.exists_inducesPlace E Gal(New.Ω/E) h_comap'
    let L' : New.GaloisRep.PadicPlaceEmbedding E A' ℓ :=
      { toGp := j', isOpen_range := ⟨hj'.2.1.isOpen_range⟩, e := L.e.comp c.toRingHom, inducesPlace := hj' }
    have h_crys' : New.Period.IsCrystalline (𝒥 := L'.toOverGp) (New.GaloisRep.decompRep r' A') :=
      @hgood.2 L'
    have hj'_eq (g' : New.decompGroup Gal(New.Ω/E) A') :
        j' g' = L.toGp ⟨φ g'.1, (hmem_dec g'.1).mpr g'.2⟩ := by
      refine eq_of_smul_eq_smul ((New.denseRange_emb_padicAlgCl L.e).eq fun y ↦ ?_)
      have h1 := hj'.1.2 g' (c.symm y)
      change j' g' (L.e (c (c.symm y))) = L.e (c (g'.1 (c.symm y))) at h1
      rw [c.apply_symm_apply, ← hφ g'.1 (c.symm y), c.apply_symm_apply] at h1
      exact h1.trans (h_eq_L ⟨φ g'.1, (hmem_dec g'.1).mpr g'.2⟩ y).symm
    have h_fixed_sub : New.Period.fixedPeriods (𝒥 := L'.toOverGp) (New.GaloisRep.decompRep r' A')
        New.Period.Bmax ⊤ ≤
        New.Period.fixedPeriods (𝒥 := L.toOverGp) (New.GaloisRep.decompRep r A)
          New.Period.Bmax ⊤ := by
      intro x hx
      rw [New.Period.mem_fixedPeriods_iff, Filter.eventually_top] at hx ⊢
      intro g
      let g' : Gal(New.Ω/E) := φ.symm g.1
      have hg'_eq : φ g' = g.1 := φ.apply_symm_apply g.1
      have hg'_dec : g' ∈ New.decompGroup Gal(New.Ω/E) A' := (hmem_dec g').mp (hg'_eq ▸ g.2)
      let gE' : New.decompGroup Gal(New.Ω/E) A' := ⟨g', hg'_dec⟩
      have hgp : L'.toGp gE' = L.toGp g := (hj'_eq gE').trans (congrArg L.toGp (Subtype.ext hg'_eq))
      have hrep : New.GaloisRep.decompRep r' A' gE' = New.GaloisRep.decompRep r A g := rfl
      have hx' := hx gE'
      rwa [New.Period.tensorAction, hgp, hrep] at hx'
    rw [New.Period.IsCrystalline, New.Period.IsAdmissible, Submodule.eq_top_iff'] at h_crys' ⊢
    intro x
    exact Submodule.span_mono h_fixed_sub (h_crys' x)

/-- Conjugating a `CarayolPartialGalRepData` by a lift `c₀ ∈ Gal(New.Ω/F)` of `starRingEnd E`
produces a `CarayolPartialGalRepData` swapping `wE ↔ star wE`, transferring `IsGoodAt` and
`PolyKillsAt` from `w₀` to `star w₀`. -/
theorem carayolPartialGalRep_conj_star {ℓ d k : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {D : QuatAlg F} {τ₀ : InfinitePlace F} {w : QuatWeight F} {a_T a_S : New.FinPlace F → ℂ}
    (h₁ : CarayolPartialGalRepData ℓ F d D τ₀ k w a_T a_S)
    {w₀ : New.FinPlace (cmCompositum F d)} {u₀ : New.FinPlace F}
    (hw₀_good : ∀ A : New.ClosurePlace, New.IsPlaceOver A w₀ →
      New.GaloisRep.IsGoodAt h₁.ρ A ∧
      ∀ s : Gal(New.Ω / cmCompositum F d), New.IsFrob A w₀.q s⁻¹ →
        New.GaloisRep.PolyKillsAt h₁.ρ A s (carayolHeckePoly u₀.q (New.ιℓ (a_T u₀)) (New.ιℓ (a_S u₀)))) :
    ∃ h₂ : CarayolPartialGalRepData ℓ F d D τ₀ k w a_T a_S,
      ∀ A : New.ClosurePlace, New.IsPlaceOver A (star w₀) →
        New.GaloisRep.IsGoodAt h₂.ρ A ∧
        ∀ s : Gal(New.Ω / cmCompositum F d), New.IsFrob A (star w₀).q s⁻¹ →
          New.GaloisRep.PolyKillsAt h₂.ρ A s (carayolHeckePoly u₀.q (New.ιℓ (a_T u₀)) (New.ιℓ (a_S u₀))) := by
  let E := cmCompositum F d
  let f_lift := (IsScalarTower.toAlgHom F E New.Ω).comp
    ({ toRingEquiv := starRingAut, commutes' := cmCompositum_star_algebraMap F d } : E ≃ₐ[F] E).toAlgHom
  let c₀ : Gal(New.Ω/F) := Normal.algHomEquivAut F New.Ω New.Ω (f_lift.liftNormal New.Ω)
  have hc₀ (x : E) : c₀ (algebraMap E New.Ω x) = algebraMap E New.Ω (star x) :=
    (DFunLike.congr_fun ((Normal.algHomEquivAut F New.Ω New.Ω).symm_apply_apply (f_lift.liftNormal New.Ω))
      (algebraMap E New.Ω x)).trans (by simpa [f_lift] using AlgHom.liftNormal_commutes f_lift New.Ω x)
  have hc₀_inv (x : E) : c₀.symm (algebraMap E New.Ω x) = algebraMap E New.Ω (star x) := by
    rw [AlgEquiv.symm_apply_eq]; simpa [star_star] using (hc₀ (star x)).symm
  let conjAut (g : Gal(New.Ω/E)) : Gal(New.Ω/E) :=
    { toRingEquiv := c₀.toRingEquiv.symm.trans (g.toRingEquiv.trans c₀.toRingEquiv)
      commutes' := fun x ↦ by
        change c₀ (g (c₀.symm (algebraMap E New.Ω x))) = algebraMap E New.Ω x
        rw [hc₀_inv, g.commutes, hc₀, star_star] }
  let conjAutInv (g : Gal(New.Ω/E)) : Gal(New.Ω/E) :=
    { toRingEquiv := c₀.toRingEquiv.trans (g.toRingEquiv.trans c₀.toRingEquiv.symm)
      commutes' := fun x ↦ by
        change c₀.symm (g (c₀ (algebraMap E New.Ω x))) = algebraMap E New.Ω x
        rw [hc₀, g.commutes, hc₀_inv, star_star] }
  let φ : Gal(New.Ω/E) ≃* Gal(New.Ω/E) :=
    { toFun := conjAut, invFun := conjAutInv
      left_inv := fun g ↦ AlgEquiv.ext fun x ↦ by change c₀.symm (c₀ (g (c₀.symm (c₀ x)))) = g x; simp
      right_inv := fun g ↦ AlgEquiv.ext fun x ↦ by change c₀ (c₀.symm (g (c₀ (c₀.symm x)))) = g x; simp
      map_mul' := fun g₁ g₂ ↦ AlgEquiv.ext fun x ↦ by
        change c₀ (g₁ (g₂ (c₀.symm x))) = c₀ (g₁ (c₀.symm (c₀ (g₂ (c₀.symm x))))); simp }
  have hφ (g : Gal(New.Ω/E)) (x : New.Ω) : φ g (c₀ x) = c₀ (g x) := by
    change c₀ (g (c₀.symm (c₀ x))) = c₀ (g x); simp
  have hφ_symm_cont : Continuous φ.symm := by
    let incl : Gal(New.Ω/E) →* Gal(New.Ω/F) :=
      (galCompositumSubgroup F d).subtype.comp (galCompositumEquiv F d).toMonoidHom
    have h_emb : Topology.IsOpenEmbedding incl :=
      New.isOpenEmbedding_galois_restrict incl fun _ _ ↦ rfl
    rw [h_emb.isInducing.continuous_iff]
    have h_eq : (incl ∘ φ.symm) = fun g ↦ c₀⁻¹ * incl g * c₀ := by
      ext g x; change c₀.symm (g (c₀ x)) = c₀.symm (g (c₀ x)); rfl
    rw [h_eq]
    exact ((continuous_const.mul h_emb.continuous).mul continuous_const)
  have hcomap_over {wE : New.FinPlace E} {A : New.ClosurePlace} (hA : New.IsPlaceOver A wE) :
      New.IsPlaceOver (A.comap c₀.toRingHom) (star wE) := fun x ↦ by
    change (A.comap c₀.toRingEquiv.toRingHom).valuation (algebraMap E New.Ω (x : E)) < 1 ↔ x ∈ (star wE).asIdeal
    rw [mem_comap_lt_one_iff c₀.toRingEquiv, New.mem_star_place]
    change A.valuation (c₀ (algebraMap E New.Ω (x : E))) < 1 ↔ _
    rw [hc₀]; exact hA (star x)
  have hq_star (wE : New.FinPlace E) : (star wE).q = wE.q := by
    let st : 𝓞 E ≃+* 𝓞 E := starRingAut
    have heq : (star wE).asIdeal = wE.asIdeal.map st.toRingHom := by
      ext x; rw [New.mem_star_place, Ideal.mem_map_iff_of_surjective st.toRingHom st.surjective]
      exact ⟨fun h ↦ ⟨star x, h, by simp [st]⟩, fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx]; simpa [st] using hy⟩
    show Ideal.absNorm (star wE).asIdeal = Ideal.absNorm wE.asIdeal
    rw [heq, Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
    exact Nat.card_congr (Ideal.quotientEquiv wE.asIdeal (wE.asIdeal.map st.toRingHom) st rfl).toEquiv.symm
  have hfrob_comap {A : New.ClosurePlace} {q : ℕ} {s : Gal(New.Ω/E)}
      (hs : New.IsFrob A q s⁻¹) : New.IsFrob (A.comap c₀.toRingHom) q (φ.symm s)⁻¹ := by
    have hinv : (φ.symm s)⁻¹ = φ.symm s⁻¹ := (map_inv φ.symm s).symm
    rw [hinv]
    refine ⟨(mem_decomp_comap_iff c₀.toRingEquiv hφ (φ.symm s⁻¹)).mp (by simpa using hs.1), fun x hx ↦ ?_⟩
    have hcx : A.valuation (c₀ x) ≤ 1 := (ValuationSubring.valuation_le_one_iff A (c₀ x)).mpr
      ((ValuationSubring.valuation_le_one_iff (A.comap c₀.toRingHom) x).mp hx)
    change (A.comap c₀.toRingEquiv.toRingHom).valuation _ < 1
    rw [mem_comap_lt_one_iff c₀.toRingEquiv]
    have h1 : c₀.toRingEquiv ((φ.symm s⁻¹) • x - x ^ q) = s⁻¹ • (c₀ x) - (c₀ x) ^ q := by
      change c₀ (φ.symm s⁻¹ x - x ^ q) = s⁻¹ (c₀ x) - (c₀ x) ^ q
      rw [map_sub, map_pow, ← hφ (φ.symm s⁻¹) x, φ.apply_symm_apply]
    rw [h1]; exact hs.2 (c₀ x) hcx
  let ρ₂ : New.GalRep ℓ E (Fin 2) := h₁.ρ.comp φ.symm.toMonoidHom
  have hnondeg₂ : New.IsTraceNondeg ρ₂ :=
    h₁.isTraceNondeg.comp φ.symm.toMonoidHom (by rw [MonoidHom.range_eq_top.mpr φ.symm.surjective]; infer_instance)
  refine ⟨⟨ρ₂, h₁.continuous.comp hφ_symm_cont, hnondeg₂, h₁.S_most,
    fun v hsp hvS hvℓ hsib hchi wE hw_bel hst hq A hA ↦ ?_⟩, fun A hA ↦ ?_⟩
  · have hA' : New.IsPlaceOver (A.comap c₀.toRingHom) (star wE) := hcomap_over hA
    have h1 := h₁.good_most v hsp hvS hvℓ hsib hchi (star wE) (by rwa [star_place_below_eq])
      (by simpa [star_star] using hst.symm) ((hq_star wE).trans hq) (A.comap c₀.toRingHom) hA'
    refine ⟨fun g hg ↦ ?_, fun s hs ↦ ?_⟩
    · have hg' : φ.symm g ∈ New.inertiaGroup Gal(New.Ω/E) (A.comap c₀.toRingHom) :=
        ⟨(mem_decomp_comap_iff c₀.toRingEquiv hφ (φ.symm g)).mp (by simpa using hg.mem_decompGroup), fun x hx ↦ by
          have hcx : A.valuation (c₀ x) ≤ 1 := (ValuationSubring.valuation_le_one_iff A (c₀ x)).mpr
            ((ValuationSubring.valuation_le_one_iff (A.comap c₀.toRingHom) x).mp hx)
          change (A.comap c₀.toRingEquiv.toRingHom).valuation _ < 1
          rw [mem_comap_lt_one_iff c₀.toRingEquiv]
          have h1' : c₀.toRingEquiv ((φ.symm g) • x - x) = g • (c₀ x) - c₀ x := by
            change c₀ (φ.symm g x - x) = g (c₀ x) - c₀ x
            rw [map_sub, ← hφ (φ.symm g) x, φ.apply_symm_apply]
          rw [pow_one, h1']; simpa [pow_one] using hg.valuation_sub_pow_lt_one hcx⟩
      exact h1.1 _ hg'
    · exact h1.2 (φ.symm s) (by simpa [hq_star] using hfrob_comap hs)
  · have hA' : New.IsPlaceOver (A.comap c₀.toRingHom) w₀ := by simpa [star_star] using hcomap_over hA
    obtain ⟨hgood', hkill'⟩ := hw₀_good (A.comap c₀.toRingHom) hA'
    refine ⟨isGoodAt_of_galoisConj c₀.toRingEquiv hφ hgood', fun s hs ↦ ?_⟩
    have hs' : New.IsFrob (A.comap c₀.toRingHom) w₀.q (φ.symm s)⁻¹ := by
      simpa [hq_star] using hfrob_comap hs
    have hk := New.GaloisRep.polyKillsAt_of_retract (r := ρ₂) (r' := h₁.ρ) (φ := φ.toMonoidHom)
      c₀.toRingEquiv hφ Filter.univ_mem (fun g _ ↦ by simp [ρ₂])
      (Matrix.one_mul (1 : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)))
      (Set.mem_univ (φ.symm s)) (hkill' (φ.symm s) hs')
    simpa using hk

end GaloisStarConjugation

end Lib.HilbertGalois.Carayol
