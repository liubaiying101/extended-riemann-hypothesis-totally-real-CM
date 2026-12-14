module

public import Lib.HilbertGalois.Carayol.CarayolOddRankGlue
public import Lib.HilbertGalois.Carayol.CarayolRealSplitting
public import Lib.HilbertGalois.Carayol.CarayolSplitPrimeShimura
import Lib.GaloisRep.Main.OddRank
import Lib.HilbertGalois.Carayol.CarayolSimilCMTypeSheet
import Mathlib.Algebra.Order.Star.Real

/-!
# `OddRank` gluing for split-prime Carayol realization (`CarayolSplitPrimeShimuraProp`)

Defines `CarayolSplitPrimeCurveGalRepData` and `CarayolSplitPrimeCMRealizationProp`, and proves
`carayolSplitPrimeShimura_of_cmSplitPrimeRealization` via `New.GaloisRep.exists_attached_of_open_subgroups`.
Under `Lib.BrumerStark.GoodBase F`, every finite place automatically admits a sibling place via
`hasSiblingPlace_of_goodBase`, so the auxiliary prime `d₀` comes directly from
`exists_primeSevenModEight_congr_neg_one`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix Polynomial
open scoped NumberField Matrix Pointwise

namespace Lib.HilbertGalois.Carayol

/-- Split-prime 2-dimensional Galois representation output from `M_{D, E}` + Kuga–Sato `A^ν`
over a CM quadratic extension `E / F` (requiring `good_away` and `good_at_ell` only at places
with a sibling place over the same rational prime). -/
structure CarayolSplitPrimeCurveGalRepData (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    (d : ℕ) [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (D : QuatAlg F) (τ₀ : InfinitePlace F) (k : ℕ) (w : QuatWeight F)
    (S : Finset (New.FinPlace F)) (a_T a_S : New.FinPlace F → ℂ) where
  ρ : New.GalRep ℓ (cmCompositum F d) (Fin 2)
  continuous : Continuous ρ
  isTraceNondeg : New.IsTraceNondeg ρ
  good_away :
    ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v → v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal → HasSiblingPlace v →
      New.chiK d v.q.minFac = 1 →
      ∀ wE : New.FinPlace (cmCompositum F d), wE.below F = v → star wE ≠ wE → wE.q = v.q →
        ∀ A : New.ClosurePlace, New.IsPlaceOver A wE →
          (∀ g ∈ New.inertiaGroup Gal(New.Ω / cmCompositum F d) A, ρ g = 1) ∧
          (∀ s : Gal(New.Ω / cmCompositum F d), New.IsFrob A wE.q s⁻¹ →
            Matrix.trace (ρ s : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = New.ιℓ (a_T v) ∧
            (ρ s : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = New.ιℓ ((v.q : ℂ) * a_S v))
  good_at_ell :
    ∀ u : New.FinPlace F, (ℓ : 𝓞 F) ∈ u.asIdeal → HasSiblingPlace u →
      New.inducedPrime (p := ℓ) τ₀.embedding = u → D.IsSplitAtFinPlace u → u ∉ S →
      (∀ τ : InfinitePlace F, New.inducedPrime (p := ℓ) τ.embedding = u → w.k τ = k ∧ w.detPow τ = 0) →
      ∀ wE : New.FinPlace (cmCompositum F d), wE.below F = u → star wE ≠ wE → wE.q = u.q →
        ∀ A : New.ClosurePlace, New.IsPlaceOver A wE →
          New.GaloisRep.IsGoodAt ρ A ∧
          (New.inducedPrime (p := ℓ) (cmEmbAt F d τ₀) = wE →
            HasJumpsAtEmb ρ A (cmEmbAt F d τ₀) ({0, (k : ℤ) - 1} : Multiset ℤ)) ∧
          ∀ s : Gal(New.Ω / cmCompositum F d), New.IsFrob A wE.q s⁻¹ →
            New.GaloisRep.PolyKillsAt ρ A s (carayolHeckePoly u.q (New.ιℓ (a_T u)) (New.ιℓ (a_S u)))

/-- **Split-prime Carayol CM realization contract**: produces `CarayolSplitPrimeCurveGalRepData`
over `E_d = cmCompositum F d` for a good base field `F` and quaternion algebra ramified at `{v₀}`
with `v₀ ∣ ℓ`. -/
def CarayolSplitPrimeCMRealizationProp : Prop :=
  ∀ (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω],
    Lib.BrumerStark.GoodBase F →
    ∀ (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀),
    D.IsIndefiniteCurveQuat τ₀ →
    (∃ v₀ : New.FinPlace F, (ℓ : 𝓞 F) ∈ v₀.asIdeal ∧ D.ramFinPlaces = {v₀}) →
    ∀ (φ : ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v →
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (k : ℕ), 2 ≤ k → ∀ (w : QuatWeight F), (∀ τ : InfinitePlace F, 2 ≤ w.k τ) → 3 ≤ w.k τ₀ →
    (∀ τ : InfinitePlace F, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ)) →
    ∀ (𝒪 : D.QuatOrder) (K : Subgroup D.QuatAdelic), IsOpen (K : Set D.QuatAdelic) → K ≤ D.adelicOrderUnits 𝒪 →
    ∀ (S : Finset (New.FinPlace F)),
    (∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S → IsMaximalCompactAt D K v (φ v hv)) →
    ∀ (f_D : IndefQuatFn D τ₀ w), f_D ∈ IndefQuatForms D τ₀ hsplit w K → f_D ≠ 0 →
    ∀ (a_T a_S : New.FinPlace F → ℂ),
    (∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S → indefQuatHeckeT D v (φ v hv) K f_D = a_T v • f_D) →
    (∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S → ∀ z : UpperHalfPlane,
      quatRightTranslate (D.diagAtPlace v (φ v hv) (New.uniformizer v) (New.uniformizer v)) (f_D z) = a_S v • f_D z) →
    (New.inducedPrime (p := ℓ) τ₀.embedding ∉ S) →
    D.IsSplitAtFinPlace (New.inducedPrime (p := ℓ) τ₀.embedding) →
    w.k τ₀ = k →
    ∀ (d : ℕ) [New.PrimeSevenModEight d], New.chiK d ℓ = 1 →
    haveI : NumberField.IsCMField (cmCompositum F d) := cmCompositum_isCMField F d
    Nonempty (CarayolSplitPrimeCurveGalRepData ℓ F d D τ₀ k w S a_T a_S)

section SplitPrimeGluing

private lemma isSplit_of_not_mem_ell' {ℓ : ℕ} {F : Type} [Field F] [NumberField F] {D : QuatAlg F}
    (hram : ∃ v₀ : New.FinPlace F, (ℓ : 𝓞 F) ∈ v₀.asIdeal ∧ D.ramFinPlaces = {v₀})
    {v : New.FinPlace F} (hv : (ℓ : 𝓞 F) ∉ v.asIdeal) : D.IsSplitAtFinPlace v := by
  obtain ⟨v₀, hv₀, h1⟩ := hram
  by_contra hnot; have hmem : v ∈ D.ramFinPlaces := hnot
  rw [h1, Set.mem_singleton_iff] at hmem; exact hv (hmem ▸ hv₀)

lemma carayol_chiK_eq_one_of_q_eq_prime {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Algebra F New.Ω] {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {wE : New.FinPlace (cmCompositum F d)} {p : ℕ} (hp : p.Prime) (hq : wE.q = p) (hd : (d : 𝓞 F) ∉ (wE.below F).asIdeal) :
    New.chiK d p = 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩; let : Algebra (New.QuadField d) (cmCompositum F d) := (quadFieldToCompositum F d).toAlgebra
  let u₀ : New.FinPlace (New.QuadField d) := wE.below (New.QuadField d)
  have hu₀_p : (p : 𝓞 (New.QuadField d)) ∈ u₀.asIdeal := by simpa [u₀, New.FinPlace.below, hq] using Ideal.absNorm_mem wE.asIdeal
  have : u₀.asIdeal.IsMaximal := u₀.isMaximal
  let : Field (𝓞 (New.QuadField d) ⧸ u₀.asIdeal) := Ideal.Quotient.field u₀.asIdeal
  let : Field (𝓞 (cmCompositum F d) ⧸ wE.asIdeal) := Ideal.Quotient.field wE.asIdeal
  let f : 𝓞 (New.QuadField d) ⧸ u₀.asIdeal →+* 𝓞 (cmCompositum F d) ⧸ wE.asIdeal :=
    Ideal.quotientMap wE.asIdeal (algebraMap (𝓞 (New.QuadField d)) (𝓞 (cmCompositum F d))) le_rfl
  have : Finite (𝓞 (cmCompositum F d) ⧸ wE.asIdeal) := Nat.finite_of_card_ne_zero (by rw [← Ideal.absNorm_eq_natCard]; exact (hq ▸ hp.pos).ne')
  let : Fintype (𝓞 (cmCompositum F d) ⧸ wE.asIdeal) := Fintype.ofFinite _; let : Fintype (𝓞 (New.QuadField d) ⧸ u₀.asIdeal) := Fintype.ofInjective f f.injective
  have hle : u₀.q ≤ p := by
    change u₀.asIdeal.absNorm ≤ p; rw [Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card]
    exact (Fintype.card_le_of_injective f f.injective).trans (by rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard]; exact hq.le)
  have hne_neg : New.chiK d p ≠ -1 := (New.QuadField.q_eq_iff_chiK_ne_neg_one u₀ hu₀_p).mp (le_antisymm hle (carayol_prime_le_q_of_mem hu₀_p))
  have hpd : p ≠ d := fun h ↦ hd <| by simpa [h, New.FinPlace.below, hq] using Ideal.absNorm_mem wE.asIdeal
  rcases New.chiK_cases d p with ⟨h0, _⟩ | ⟨_, h1⟩ <;> [exact absurd h0 hpd; exact h1.resolve_right hne_neg]

/-- Any `CarayolSplitPrimeCurveGalRepData` over `cmCompositum F d` yields a representation of
`galCompositumSubgroup F d` attached to `carayolHeckePolySystem a_T a_S`. -/
theorem attached_galCompositum_of_carayolSplitPrimeData {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    (hGood : Lib.BrumerStark.GoodBase F) {D : QuatAlg F} {τ₀ : InfinitePlace F} {k : ℕ} {w : QuatWeight F}
    {S : Finset (New.FinPlace F)} {a_T a_S : New.FinPlace F → ℂ}
    (hram : ∃ v₀ : New.FinPlace F, (ℓ : 𝓞 F) ∈ v₀.asIdeal ∧ D.ramFinPlaces = {v₀})
    {d : ℕ} [New.PrimeSevenModEight d] [NumberField.IsCMField (cmCompositum F d)]
    (hdata : CarayolSplitPrimeCurveGalRepData ℓ F d D τ₀ k w S a_T a_S) :
    New.GaloisRep.Attached (carayolHeckePolySystem a_T a_S)
      (hdata.ρ.comp (galCompositumEquiv F d).symm.toMonoidHom) (galCompositumSubgroup F d).subtype := by
  obtain ⟨hopen, _⟩ := galCompositumSubgroup_isOpen_and_normal F d
  have : IsClosed (galCompositumSubgroup F d : Set Gal(New.Ω/F)) := (galCompositumSubgroup F d).isClosed_of_isOpen hopen
  refine ⟨hdata.continuous.comp (New.continuous_of_equivariant_emb (RingHom.id New.Ω) fun _ _ ↦ rfl),
    hdata.isTraceNondeg.comp _ (by rw [MonoidHom.range_eq_top.mpr (galCompositumEquiv F d).symm.surjective]; infer_instance),
    hopen.isOpenMap_subtypeVal, fun η hη ↦ ?_⟩
  have h_most : ∀ᶠ y : New.FrobeniusDatum F in New.mostFrobenii F, y.place ∉ S ∧ (ℓ : 𝓞 F) ∉ y.place.asIdeal ∧
      (d : 𝓞 F) ∉ y.place.asIdeal ∧
      New.inertiaGroup Gal(New.Ω/F) y.valuationSubring ≤ galCompositumSubgroup F d :=
    New.eventually_mostFrobenii (S.finite_toSet.eventually_cofinite_notMem.and ((New.finite_natCast_mem ℓ).eventually_cofinite_notMem.and
      ((New.finite_natCast_mem d).eventually_cofinite_notMem.and (New.finite_ramified hopen))))
      fun y ⟨hS, hℓ, hd, hI⟩ ↦ ⟨hS, hℓ, hd, hI _ y.isPlaceOver⟩
  filter_upwards [h_most] with y ⟨hyS, hyℓ, hyd, hyI⟩ x hx i
  obtain ⟨wE, hwE, hwE_below, hwE_star, hwE_q⟩ := split_place_of_decompGroup_le y.isPlaceOver
    (y.isPlaceOver.decompGroup_le y.isFrob_inv hopen hyI ((show x.val = y.frob from hx) ▸ (galCompositumSubgroup F d).inv_mem x.prop))
  let s : Gal(New.Ω / cmCompositum F d) := (galCompositumEquiv F d).symm x
  have hy_chi : New.chiK d y.place.q.minFac = 1 := by
    rw [y.prime_q.minFac_eq]; exact carayol_chiK_eq_one_of_q_eq_prime y.prime_q hwE_q (hwE_below ▸ hyd)
  obtain ⟨htr, hdet⟩ := (hdata.good_away y.place (isSplit_of_not_mem_ell' hram hyℓ) hyS hyℓ
    (hasSiblingPlace_of_goodBase hGood y.place)
    hy_chi wE hwE_below hwE_star hwE_q y.valuationSubring hwE).2 s
    (by change New.IsFrob _ _ (x.val)⁻¹; rw [hwE_q, show x.val = y.frob from hx]; exact y.isFrob_inv)
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  change ‖((hdata.ρ s).val.charpoly - (carayolHeckePolySystem a_T a_S y.place).map New.ιℓ.toRingHom).coeff i‖ ≤ η
  rw [matrix_fin2_charpoly_eq, htr, hdet, carayolHeckePolySystem, carayolHeckePoly_map, carayolHeckePoly]
  simp [map_mul, map_natCast]; exact hη.le

/-- **Split-prime Stage 2 Gluing Theorem**: `CarayolSplitPrimeCMRealizationProp` implies
`CarayolSplitPrimeShimuraProp` via `New.GaloisRep.exists_attached_of_open_subgroups`. -/
theorem carayolSplitPrimeShimura_of_cmSplitPrimeRealization
    (h : CarayolSplitPrimeCMRealizationProp) : CarayolSplitPrimeShimuraProp := by
  intro ℓ _ _ F _ _ _ _ hGood D τ₀ hsplit hindef hram φ k hk w hw_ge hw3 hw_wt 𝒪 K hK_open hK_le
    S hK_max f_D hf_D hf_ne a_T a_S ha_T ha_S hu₀_S hu₀_split hu₀_wt
  let D_F : ℕ := Ideal.absNorm (differentIdeal ℤ (𝓞 F)); let B₀ : ℕ := max ℓ (max D_F (S.sup New.FinPlace.q))
  obtain ⟨d₀, hd₀_prime, hd₀_mod8, hd₀_gt, hd₀_dvd⟩ := exists_primeSevenModEight_congr_neg_one B₀ {ℓ}
  have : Fact d₀.Prime := ⟨hd₀_prime⟩; have : New.PrimeSevenModEight d₀ := ⟨hd₀_mod8⟩; have : NumberField.IsCMField (cmCompositum F d₀) := cmCompositum_isCMField F d₀
  have hchi₀_ell : New.chiK d₀ ℓ = 1 := chiK_eq_one_of_two_or_dvd_add_one <|
    if h2 : ℓ = 2 then .inl h2 else .inr (hd₀_dvd ℓ (Finset.mem_singleton_self ℓ) Fact.out h2)
  obtain ⟨hdata₀⟩ := h ℓ F hGood D τ₀ hsplit hindef hram φ k hk w hw_ge hw3 hw_wt 𝒪 K hK_open hK_le S hK_max f_D hf_D hf_ne a_T a_S ha_T ha_S hu₀_S hu₀_split hu₀_wt d₀ hchi₀_ell
  obtain ⟨P₀, hd₀P₀⟩ := New.FinPlace.exists_natCast_mem F d₀
  have hd₀_unram : (d₀ : 𝓞 F) ∉ P₀.asIdeal ^ 2 := fun hsq ↦ by
    have : (Ideal.span {(d₀ : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hd₀_prime).irreducible
    have hdvd_diff : P₀.asIdeal ∣ differentIdeal ℤ (𝓞 F) := by
      simpa using pow_sub_one_dvd_differentIdeal ℤ P₀.asIdeal 2 (by simp [hd₀_prime.ne_zero])
        (by simp [Ideal.map_span, hsq] : P₀.asIdeal ^ 2 ∣ (Ideal.span {(d₀ : ℤ)}).map (algebraMap ℤ (𝓞 F)))
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero (by simpa [D_F, Ideal.absNorm_eq_zero_iff] using differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F)))
      ((P₀.natCast_mem_iff_dvd hd₀P₀).mp (Ideal.le_of_dvd hdvd_diff (Ideal.absNorm_mem _)))
    have := le_trans (le_max_left _ _) (le_max_right ℓ (max D_F (S.sup New.FinPlace.q))); omega
  have hP₀_sib : HasSiblingPlace P₀ := hasSiblingPlace_of_goodBase hGood P₀
  have hP₀_not_S : P₀ ∉ S := fun hmem ↦ by
    have := Finset.le_sup (f := New.FinPlace.q) hmem; have := carayol_prime_le_q_of_mem hd₀P₀; have := le_trans (le_max_right D_F _) (le_max_right ℓ (max D_F (S.sup New.FinPlace.q))); omega
  have hP₀_not_ell : (ℓ : 𝓞 F) ∉ P₀.asIdeal := fun hmem ↦ by
    have := Nat.le_of_dvd (Fact.out : ℓ.Prime).pos ((P₀.natCast_mem_iff_dvd hd₀P₀).mp hmem); have := le_max_left ℓ (max D_F (S.sup New.FinPlace.q)); omega
  let A₀ : New.ClosurePlace := New.placeOver P₀; have hA₀ : New.IsPlaceOver A₀ P₀ := P₀.isPlaceOver_placeOver
  obtain ⟨s₀, hs₀_in, hs₀_neg⟩ := cmCompositum_inertia_moves_sqrtNegDOmega F hd₀P₀ hd₀_unram hA₀
  choose d hd_prime hd_mod8 _ hd_dvd using fun T : ℕ ↦ exists_primeSevenModEight_congr_neg_one 0 (Finset.range (T + 1) ∪ {ℓ, d₀})
  have (T : ℕ) : Fact (d T).Prime := ⟨hd_prime T⟩; have (T : ℕ) : New.PrimeSevenModEight (d T) := ⟨hd_mod8 T⟩; have (T : ℕ) : NumberField.IsCMField (cmCompositum F (d T)) := cmCompositum_isCMField F (d T)
  have hchi_T (T p : ℕ) [Fact p.Prime] (hp : p ∈ Finset.range (T + 1) ∪ {ℓ, d₀}) : New.chiK (d T) p = 1 :=
    chiK_eq_one_of_two_or_dvd_add_one <| if h2 : p = 2 then .inl h2 else .inr (hd_dvd T p hp Fact.out h2)
  let hdata (T : ℕ) := (h ℓ F hGood D τ₀ hsplit hindef hram φ k hk w hw_ge hw3 hw_wt 𝒪 K hK_open hK_le S hK_max f_D hf_D hf_ne a_T a_S ha_T ha_S hu₀_S hu₀_split hu₀_wt (d T) (hchi_T T ℓ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))).some
  let N₀ := galCompositumSubgroup F d₀; have : N₀.Normal := (galCompositumSubgroup_isOpen_and_normal F d₀).2
  let ρ₀ : N₀ →* GL (Fin 2) (PadicAlgCl ℓ) := hdata₀.ρ.comp (galCompositumEquiv F d₀).symm.toMonoidHom; have hρ₀ := attached_galCompositum_of_carayolSplitPrimeData hGood hram hdata₀
  let N (T : ℕ) := galCompositumSubgroup F (d T); have (T : ℕ) : (N T).Normal := (galCompositumSubgroup_isOpen_and_normal F (d T)).2
  let ρ (T : ℕ) : N T →* GL (Fin 2) (PadicAlgCl ℓ) := (hdata T).ρ.comp (galCompositumEquiv F (d T)).symm.toMonoidHom; have hρ (T : ℕ) := attached_galCompositum_of_carayolSplitPrimeData hGood hram (hdata T)
  have h_kill : ∀ s ∈ (New.inertiaGroup Gal(New.Ω/F) A₀ : Set Gal(New.Ω/F)),
      ∀ (c : Gal(New.Ω/F)) (T : ℕ), ∃ h_mem : c * s * c⁻¹ ∈ N T, ρ T ⟨c * s * c⁻¹, h_mem⟩ = 1 := fun s hs c T ↦ by
    have hchi₀ := hchi_T T d₀ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    obtain ⟨hdec, wE, hwE, hwE_below, hwE_star, hwE_q⟩ := split_decompGroup_le_galCompositumSubgroup hchi₀ hd₀P₀ (hA₀.smul c)
    have hs' := New.IsFrob.conj hs c
    exact ⟨hdec hs'.1, ((hdata T).good_away P₀ (isSplit_of_not_mem_ell' hram hP₀_not_ell) hP₀_not_S hP₀_not_ell hP₀_sib ((carayol_minFac_eq_of_mem hd₀_prime hd₀P₀).symm ▸ hchi₀) wE hwE_below hwE_star hwE_q (c • A₀) hwE).1 _ hs'⟩
  have h_frob : ∀ (y : New.FinPlace F) (A : New.ClosurePlace) (s : Gal(New.Ω/F)),
      y.q.Prime → New.IsPlaceOver A y → New.IsFrob A y.q s → ∃ T : ℕ, s ∈ N T := fun y A s hy_prime hyA hs_frob ↦ by
    have : Fact y.q.Prime := ⟨hy_prime⟩; exact ⟨y.q, (split_decompGroup_le_galCompositumSubgroup
      (hchi_T y.q y.q (Finset.mem_union_left _ (Finset.mem_range.mpr (Nat.lt_succ_self _)))) (Ideal.absNorm_mem _) hyA).1 hs_frob.1⟩
  obtain ⟨R, hR⟩ := New.GaloisRep.exists_attached_of_open_subgroups hρ₀ (fun T ↦ (galCompositumSubgroup_isOpen_and_normal F (d T)).1)
    hρ (fun H hIH g ↦ coset_meet_of_neg_sqrtNegDOmega F hd₀_prime.ne_zero ⟨s₀, hs₀_in, hs₀_neg⟩ H hIH g) h_kill h_frob
  have hR_top : New.GaloisRep.Attached (carayolHeckePolySystem a_T a_S) (R.comp (⊤ : Subgroup Gal(New.Ω/F)).subtype) (⊤ : Subgroup Gal(New.Ω/F)).subtype :=
    ⟨hR.continuous.comp continuous_subtypeVal, hR.isTraceNondeg.comp _ (by rw [Subgroup.range_subtype]; infer_instance),
     (Subgroup.isOpen_mono le_top (galCompositumSubgroup_isOpen_and_normal F d₀).1).isOpenMap_subtypeVal,
     fun η hη ↦ (hR.eventually_norm_coeff_le hη).mono fun y hy x hx i ↦ hy x.val hx i⟩
  refine ⟨R, hR.continuous, hR.isTraceNondeg, ?_, ?_⟩
  · intro v hv_split hv_S hv_ell A hA
    obtain ⟨p, -, -, hpv, hp_prime, -⟩ := v.asIdeal.exists_prime_and_absNorm_eq_pow; have : Fact p.Prime := ⟨hp_prime⟩
    have hchi_p := hchi_T v.q p (Finset.mem_union_left _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (carayol_prime_le_q_of_mem hpv))))
    obtain ⟨hdec, wE, hwE, hwE_below, hwE_star, hwE_q⟩ := split_decompGroup_le_galCompositumSubgroup hchi_p hpv hA
    obtain ⟨Q, hQ⟩ := exists_conj_on_inf_of_attached (hρ v.q) hR_top
    have hconj (g : N v.q) : R g.1 = Q⁻¹ * (ρ v.q) g * Q := Units.ext <| by
      have h1 : ((ρ v.q) g).val * Q.val = Q.val * (R g.1).val := hQ ⟨g.1, g.2, Subgroup.mem_top _⟩
      simpa [Matrix.mul_assoc] using (congrArg (Q.val⁻¹ * ·) h1).symm
    have hgood := (hdata v.q).good_away v hv_split hv_S hv_ell (hasSiblingPlace_of_goodBase hGood v) ((carayol_minFac_eq_of_mem hp_prime hpv).symm ▸ hchi_p) wE hwE_below hwE_star hwE_q A hwE
    refine ⟨fun g hg ↦ by rw [hconj ⟨g, hdec hg.1⟩, show (ρ v.q) ⟨g, hdec hg.1⟩ = 1 from by simpa [ρ] using hgood.1 _ hg, mul_one, inv_mul_cancel], fun s hs_frob ↦ ?_⟩
    have hsN : s ∈ N v.q := inv_mem_iff.mp (hdec hs_frob.1); let sE := (galCompositumEquiv F (d v.q)).symm ⟨s, hsN⟩
    obtain ⟨htr, hdet⟩ := hgood.2 sE (by change New.IsFrob A wE.q s⁻¹; rwa [hwE_q])
    rw [show (R s : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = Q.val⁻¹ * ((hdata v.q).ρ sE).val * Q.val from by simpa [ρ, sE] using congrArg Units.val (hconj ⟨s, hsN⟩)]
    exact ⟨by simpa [Matrix.trace_mul_cycle, Q.val_inv] using htr, by rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, ← Matrix.coe_units_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul, hdet]⟩
  · intro u hu_ell hu_ind hu_split hu_S hu_wt A hA
    have hu_sib : HasSiblingPlace u := hasSiblingPlace_of_goodBase hGood u
    obtain ⟨hdec₀, wE, hwE, hwE_below, hwE_star, hwE_q⟩ := split_decompGroup_le_galCompositumSubgroup hchi₀_ell hu_ell hA
    obtain ⟨Q₀, hQ₀⟩ := exists_conj_on_inf_of_attached hρ₀ hR_top
    let φ₀ : Gal(New.Ω / cmCompositum F d₀) →* Gal(New.Ω / F) := N₀.subtype.comp (galCompositumEquiv F d₀).toMonoidHom
    have hdec₀' : ∀ g ∈ New.decompGroup Gal(New.Ω/F) A, ∃ g' : Gal(New.Ω / cmCompositum F d₀), φ₀ g' = g := fun g hg ↦ ⟨(galCompositumEquiv F d₀).symm ⟨g, hdec₀ hg⟩, by simp [φ₀]⟩
    have hconj₀ : ∀ g : Gal(New.Ω / cmCompositum F d₀), (hdata₀.ρ g).val * Q₀.val = Q₀.val * (R (φ₀ g)).val := fun g ↦ by
      have h1 : (ρ₀ (galCompositumEquiv F d₀ g)).val * Q₀.val = Q₀.val * (R (φ₀ g)).val := hQ₀ ⟨(galCompositumEquiv F d₀ g).1, (galCompositumEquiv F d₀ g).2, Subgroup.mem_top _⟩
      simpa [ρ₀] using h1
    obtain ⟨hgood, -, hkills⟩ := hdata₀.good_at_ell u hu_ell hu_sib hu_ind hu_split hu_S hu_wt wE hwE_below hwE_star hwE_q A hwE
    have hR_good := isGoodAt_of_conj_on_split_decomp φ₀ (fun _ _ ↦ rfl) hdec₀' hconj₀ hgood
    refine ⟨hR_good, ?_, fun s hs_frob ↦ ?_⟩
    · let wE₁ := New.inducedPrime (p := ℓ) (cmEmbAt F d₀ τ₀)
      have hwE₁_bel : wE₁.below F = u := by
        ext x; change algebraMap (𝓞 F) (𝓞 (cmCompositum F d₀)) x ∈ wE₁.asIdeal ↔ x ∈ u.asIdeal
        rw [← hu_ind, New.mem_placeOfEmb, New.mem_placeOfEmb]
        have h1 : cmEmbAt F d₀ τ₀ (algebraMap F (cmCompositum F d₀) (x : F)) = τ₀.embedding (x : F) := by
          simpa [HilbertModularForms.realEmb, InfinitePlace.embedding_of_isReal_apply (NumberField.IsTotallyReal.isReal τ₀)] using
            (cmEmbAt_spec (F := F) d₀ τ₀).1 (x : F)
        change ‖New.ιℓ (cmEmbAt F d₀ τ₀ (algebraMap F (cmCompositum F d₀) (x : F)))‖ < 1 ↔ _; rw [h1]; rfl
      let A₁ := New.placeOver wE₁
      have hA₁_u : New.IsPlaceOver A₁ u := fun x ↦ by
        have h1 := wE₁.isPlaceOver_placeOver (RingOfIntegers.mapRingHom (algebraMap F (cmCompositum F d₀)) x)
        rw [← hwE₁_bel]; exact h1
      obtain ⟨-, wE₁', hwE₁', hwE₁'_bel, hwE₁'_st, hwE₁'_q⟩ := split_decompGroup_le_galCompositumSubgroup hchi₀_ell hu_ell hA₁_u
      have hwE₁'_eq : wE₁' = wE₁ := hwE₁'.unique wE₁.isPlaceOver_placeOver
      have hjumps₁ := (hdata₀.good_at_ell u hu_ell hu_sib hu_ind hu_split hu_S hu_wt wE₁' hwE₁'_bel hwE₁'_st hwE₁'_q A₁ hwE₁').2.1 hwE₁'_eq.symm
      exact hasJumpsAtEmb_of_cmCompositum_conj hk hchi₀_ell φ₀ (fun _ _ ↦ rfl) hconj₀ hu_ind hA hR_good wE₁.isPlaceOver_placeOver hjumps₁
    · obtain ⟨s', hs'⟩ := hdec₀' s (inv_mem_iff.mp hs_frob.1)
      have hpoly := (New.GaloisRep.polyKillsAt_of_retract (RingEquiv.refl New.Ω) (fun _ _ ↦ rfl) Filter.univ_mem
        (fun g _ ↦ hconj₀ g) Q₀.inv_val (Set.mem_univ s') (by
          rw [show ValuationSubring.comap A (↑(RingEquiv.refl New.Ω) : New.Ω →+* New.Ω) = A from by ext; rfl]
          exact hkills s' (by change New.IsFrob A wE.q (φ₀ s')⁻¹; rw [hs', hwE_q]; exact hs_frob)))
      rw [hs'] at hpoly; simpa [carayolHeckePoly, map_mul, map_natCast] using hpoly
end SplitPrimeGluing
end Lib.HilbertGalois.Carayol
