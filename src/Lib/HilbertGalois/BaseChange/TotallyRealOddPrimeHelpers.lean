module

public import Lib.GaloisRep.Main.SelmerModules
public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.ClassField.Global.ArtinMap
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.RegularLocalRing.Defs
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Shared helpers for odd-prime `p` totally real cyclic steps

Provides `cmConj_algebraMap_totallyReal`, `exists_local_char_ker_eq`, `decompGroup_le_of_isSquare`,
`isSplit_and_localNorm_surjective_of_decompGroup_le`, `extendSymmQZChar`, `range_localNormAt_eq`,
and `q_eq_of_uniformizer_mem_range`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology
open scoped NumberField nonZeroDivisors Pointwise Classical Polynomial

namespace Lib.HilbertGalois.BaseChange

section TotallyRealOddPrimeHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

omit [NumberField F] in
lemma cmConj_algebraMap_totallyReal (a : F) :
    New.cmConj (algebraMap F New.Ω a) = algebraMap F New.Ω a := by
  obtain ⟨j, hj⟩ := New.isComplexConj_cmConj
  exact j.injective ((hj _).trans (by
    simpa [ComplexEmbedding.IsReal, RingHom.ext_iff] using
      DFunLike.congr_fun (IsTotallyReal.complexEmbedding_isReal (j.comp (algebraMap F New.Ω))) a))

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
lemma exists_local_char_ker_eq (v : New.FinPlace F) (p : ℕ) (hp : p.Prime)
    (H : Subgroup (New.LocField v)ˣ) (hH_idx : H.index = p) :
    ∃ χ_v : (New.LocField v)ˣ →* Multiplicative New.QZ,
      χ_v.ker = H ∧ ∀ z : (New.LocField v)ˣ, χ_v z ^ p = 1 := by
  have hcard : Nat.card ((New.LocField v)ˣ ⧸ H) = p := hH_idx
  have : H.FiniteIndex := ⟨hH_idx ▸ hp.ne_zero⟩
  have : Finite ((New.LocField v)ˣ ⧸ H) := Nat.finite_of_card_ne_zero (hcard ▸ hp.ne_zero)
  let _ := Fintype.ofFinite ((New.LocField v)ˣ ⧸ H)
  have : Nontrivial ((New.LocField v)ˣ ⧸ H) := Finite.one_lt_card_iff_nontrivial.mp (hcard ▸ hp.one_lt)
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : (New.LocField v)ˣ ⧸ H)
  obtain ⟨u, hu⟩ := not_forall.mp (mt New.QZ.eq_zero_of_forall_hom_eq_zero (Additive.ofMul.injective.ne hg₀))
  let χ_v : (New.LocField v)ˣ →* Multiplicative New.QZ := u.toMultiplicativeRight.comp (QuotientGroup.mk' H)
  have hle : H ≤ χ_v.ker := fun z hz ↦ by
    change Multiplicative.ofAdd (u (.ofMul (QuotientGroup.mk' H z))) = 1
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff z).mpr hz]; simp
  have hne : χ_v.ker ≠ ⊤ := fun htop ↦ hu <| by
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective g₀
    simpa [χ_v] using (htop ▸ Subgroup.mem_top z : z ∈ χ_v.ker)
  have hker : χ_v.ker = H := (hle.eq_of_not_lt fun hlt ↦ lt_irrefl _ <| by
    have hlt' := Subgroup.index_strictAnti hlt
    rwa [hH_idx, (hp.dvd_iff_eq fun h ↦ hne (Subgroup.index_eq_one.mp h)).mp
      (hH_idx ▸ Subgroup.index_dvd_of_le hle)] at hlt').symm
  refine ⟨χ_v, hker, fun z ↦ by
    rw [← map_pow, ← MonoidHom.mem_ker, hker, ← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow,
      ← hcard, Nat.card_eq_fintype_card]; exact pow_card_eq_one⟩

omit [NumberField.IsTotallyReal F] in
lemma decompGroup_le_of_isSquare {E : IntermediateField F New.Ω} {α : New.Ω}
    (hE : E = IntermediateField.adjoin F {α}) {d : F} (hα : α ^ 2 = algebraMap F New.Ω (-d))
    {u : New.FinPlace F} {y : (New.LocField u)ˣ} (hy : algebraMap F (New.LocField u) (-d) = y.val ^ 2)
    {A : New.ClosurePlace} (hAu : New.IsPlaceOver A u) :
    New.decompGroup Gal(New.Ω/F) A ≤ (AlgEquiv.restrictScalarsHom F : Gal(New.Ω/E) →* Gal(New.Ω/F)).range := by
  obtain ⟨p₀, hp₀, alg_u, j, ⟨emb_u⟩⟩ := hAu.exists_isCompletionEmb Gal(New.Ω/F)
  have hj_sq : (j α) ^ 2 = (algebraMap (New.LocField u) (PadicAlgCl p₀) y.val) ^ 2 := by
    rw [← map_pow, hα, emb_u.map_algebraMap, hy, map_pow]
  rw [(New.isClosedEmbedding_galois_restrict (Γ := Gal(New.Ω/F)) (Γ' := Gal(New.Ω/E))
    (K := F) (L := E) (AlgEquiv.restrictScalarsHom F) fun _ _ ↦ rfl).2.1]
  intro g hg; refine (_root_.mem_fixingSubgroup_iff Gal(New.Ω/F)).mpr fun _ ⟨x, hx⟩ ↦ ?_
  have hgα : g • α = α := j.injective <| by
    rw [show g • α = (⟨g, hg⟩ : New.decompGroup Gal(New.Ω/F) A) • α from rfl, emb_u.equivariant]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hj_sq with h_eq | h_eq <;> simp [h_eq, smul_algebraMap]
  exact hx ▸ (Algebra.adjoin_le fun z hz ↦ (Set.mem_singleton_iff.mp hz) ▸ hgα :
    Algebra.adjoin F {α} ≤ (g.toAlgHom : New.Ω →ₐ[F] New.Ω).equalizer (AlgHom.id F New.Ω)) (by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (IsIntegral.of_pow two_pos (by rw [hα]; exact isIntegral_algebraMap)).isAlgebraic, ← hE]; exact x.prop)

omit [NumberField.IsTotallyReal F] in
lemma isSplit_and_localNorm_surjective_of_decompGroup_le
    (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] [Algebra F E]
    [Algebra E New.Ω] [IsScalarTower F E New.Ω] [IsGalois F E]
    (h_star_F : ∀ a : F, star (algebraMap F E a) = algebraMap F E a)
    {u : New.FinPlace F} (w : New.FinPlace E) (hw : w.below F = u) {A : New.ClosurePlace} (hAu : New.IsPlaceOver A u)
    (h_dec : New.decompGroup Gal(New.Ω/F) A ≤ (AlgEquiv.restrictScalarsHom F : Gal(New.Ω/E) →* Gal(New.Ω/F)).range) :
    w.IsSplit ∧ Function.Surjective (localNormAt hw) := by
  let U_E : Subgroup Gal(New.Ω/F) := (AlgEquiv.restrictScalarsHom F : Gal(New.Ω/E) →* _).range
  have h_emb := New.isClosedEmbedding_galois_restrict (Γ := Gal(New.Ω/F)) (Γ' := Gal(New.Ω/E))
    (K := F) (L := E) (AlgEquiv.restrictScalarsHom F) fun _ _ ↦ rfl
  have : IsClosed (U_E : Set Gal(New.Ω/F)) := h_emb.1.isClosed_range
  have : New.IsProGalois U_E E New.Ω := New.IsProGalois.of_fixingSubgroup_eq (K := F) (L := E) h_emb.2.1.symm
  have : Fact U_E.IsOpen := ⟨(New.isOpenEmbedding_galois_restrict (Γ := Gal(New.Ω/F))
    (Γ' := Gal(New.Ω/E)) (K := F) (L := E) (AlgEquiv.restrictScalarsHom F) fun _ _ ↦ rfl).isOpen_range⟩
  obtain ⟨-, hne⟩ := hAu.q_eq_and_comap_ne_self_of_decompGroup_le (U := U_E) h_dec w hw
  let σ_star : E ≃ₐ[F] E := { toRingEquiv := starRingAut, commutes' := h_star_F }
  have hσ_ne : σ_star ≠ 1 := fun h1 ↦ by
    obtain ⟨φ⟩ := (inferInstance : Nonempty (E →+* ℂ))
    exact IsTotallyComplex.complexEmbedding_not_isReal φ <| ComplexEmbedding.isReal_iff.mpr <|
      RingHom.ext fun z ↦ (New.map_star_complex φ z).symm.trans (congrArg φ (AlgEquiv.congr_fun h1 z))
  refine ⟨fun h_eq ↦ hne σ_star hσ_ne <| (IsDedekindDomain.HeightOneSpectrum.ext <| Ideal.ext fun a ↦ by
    rw [New.mem_star_place]; change _ ∈ w.asIdeal ↔ star a ∈ w.asIdeal; congr! 1).trans h_eq, ?_⟩
  subst hw
  have h_surj_loc : Function.Surjective (New.locMap (algebraMap F E) rfl) := fun y ↦ by
    have h_norm := New.finAdeleIncl_adeleNorm F E (1 + New.singleAdele w (y - 1))
    have h_prod : New.evalAt w (∏ g : Gal(E/F), New.adeleMap (g : E →+* E) (1 + New.singleAdele w (y - 1))) = y := by
      rw [map_prod, Fintype.prod_eq_single 1, show ((1 : Gal(E/F)) : E →+* E) = RingHom.id E from rfl, New.adeleMap_id]
      · simp
      · intro g hg; change (New.adeleMap (g : E →+* E) (1 + New.singleAdele w (y - 1))) w = 1
        rw [New.adeleMap_apply (f := (g : E →+* E)) (u := w.comap (g : E →+* E)) (w := w) rfl]
        simp [New.singleAdele_of_ne (hne g hg)]
    refine ⟨New.adeleNorm F E (1 + New.singleAdele w (y - 1)) (w.below F), ?_⟩
    simpa [New.finAdeleIncl, New.adeleMap_apply (f := algebraMap F E) rfl] using (congrArg (New.evalAt w) h_norm).trans h_prod
  obtain ⟨_, hnorm⟩ := New.IsPlaceOver.finite_and_localNorm_eq_norm F w
  let _ : Algebra (New.LocField (w.below F)) (New.LocField w) := (New.locMap (algebraMap F E) rfl).toAlgebra
  have hrank : Module.finrank (New.LocField (w.below F)) (New.LocField w) = 1 :=
    (AlgEquiv.ofBijective (Algebra.ofId _ _) ⟨RingHom.injective _, h_surj_loc⟩).toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self _)
  intro z; refine ⟨Units.map (algebraMap (New.LocField (w.below F)) (New.LocField w)).toMonoidHom z, ?_⟩
  change New.localNorm F w _ = z; rw [hnorm]; ext; simp [Algebra.norm_algebraMap, hrank]

lemma extendSymmQZChar (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E]
    [Algebra F E] [Algebra E New.Ω] [IsScalarTower F E New.Ω] (h_fin_FE : Module.finrank F E = 2)
    (ξ : New.QZChar Gal(New.Ω/E)) (hξ_symm : ∀ g : Gal(New.Ω/E), ξ.val (New.conjGal g) = ξ.val g)
    (p : ℕ) (hp_pow : p • ξ = 0) :
    ∃ η : New.QZChar Gal(New.Ω/F), p • η = 0 ∧
      (∀ g : Gal(New.Ω/E), η.val (g.restrictScalars F) = ξ.val g) ∧
      (∀ x : New.Ω, (∀ h ∈ New.QZChar.ker η, h • x = x) → New.cmConj x = x) := by
  let c_F : Gal(New.Ω/F) := { New.cmConj.toRingEquiv with commutes' := fun a ↦ cmConj_algebraMap_totallyReal a }
  have hc_sq : c_F * c_F = 1 := by ext z; exact New.cmConj_cmConj z
  let ι : Gal(New.Ω/E) →* Gal(New.Ω/F) := AlgEquiv.restrictScalarsHom F; let U_E : Subgroup Gal(New.Ω/F) := ι.range
  have hι_inj : Function.Injective ι := fun _ _ h ↦ AlgEquiv.ext fun z ↦ congrArg (fun σ ↦ σ z) h
  have hUE_card : Nat.card (Gal(New.Ω/F) ⧸ U_E) = 2 := by
    change U_E.index = 2; rw [(New.isClosedEmbedding_galois_restrict (K := F) (L := E) ι fun _ _ ↦ rfl).2.2, h_fin_FE]
  have : U_E.Normal := Subgroup.normal_of_index_eq_two hUE_card
  have hc_not_mem : c_F ∉ U_E := by
    rintro ⟨g, hg⟩; obtain ⟨φ⟩ := (inferInstance : Nonempty (E →+* ℂ))
    exact IsTotallyComplex.complexEmbedding_not_isReal φ <| ComplexEmbedding.isReal_iff.mpr <| RingHom.ext fun z ↦ by
      have h1 : c_F (algebraMap E New.Ω z) = algebraMap E New.Ω z := by
        rw [← congrArg (fun σ ↦ σ (algebraMap E New.Ω z)) hg]; exact g.commutes z
      simpa [New.map_star_complex] using congrArg φ ((algebraMap E New.Ω).injective ((New.cmConj_algebraMap z).symm.trans h1))
  have hc_mul_mem {h : Gal(New.Ω/F)} (hh : h ∉ U_E) : c_F * h ∈ U_E := by
    have : Finite (Gal(New.Ω/F) ⧸ U_E) := Nat.finite_of_card_ne_zero (hUE_card ▸ two_ne_zero)
    let _ := Fintype.ofFinite (Gal(New.Ω/F) ⧸ U_E)
    have huniv : ({1, QuotientGroup.mk c_F} : Finset (Gal(New.Ω/F) ⧸ U_E)) = Finset.univ := Finset.eq_univ_of_card _
      (by rw [Finset.card_pair (fun e ↦ hc_not_mem (by simpa using e.symm)), Fintype.card_eq_nat_card, hUE_card])
    have hmem : (QuotientGroup.mk h : Gal(New.Ω/F) ⧸ U_E) ∈ ({1, QuotientGroup.mk c_F} : Finset _) := huniv ▸ Finset.mem_univ _
    have hmk : (QuotientGroup.mk h : Gal(New.Ω/F) ⧸ U_E) = QuotientGroup.mk c_F := by simpa [QuotientGroup.eq_one_iff, hh] using hmem
    rw [← inv_eq_of_mul_eq_one_right hc_sq, ← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hmk, inv_mul_cancel]
  have h_conj_symm (g : Gal(New.Ω/E)) : ι g * c_F = c_F * ι (New.conjGal g) := by
    ext z; change ι g (New.cmConj z) = New.cmConj (New.cmConj (ι g (New.cmConj z))); rw [New.cmConj_cmConj]
  let invι (h : Gal(New.Ω/F)) (hh : h ∈ U_E) : Gal(New.Ω/E) := hh.choose
  have hinv_spec {h : Gal(New.Ω/F)} (hh : h ∈ U_E) : ι (invι h hh) = h := hh.choose_spec
  let f : Gal(New.Ω/F) → New.QZ := fun h ↦ if hh : h ∈ U_E then ξ.val (invι h hh) else ξ.val (invι (c_F * h) (hc_mul_mem hh))
  have hf_ι (g : Gal(New.Ω/E)) : f (ι g) = ξ.val g := by
    have hg : ι g ∈ U_E := ⟨g, rfl⟩; simp only [f, hg, ↓reduceDIte, hι_inj (hinv_spec hg)]
  have hf_cι (g : Gal(New.Ω/E)) : f (c_F * ι g) = ξ.val g := by
    have hg : c_F * ι g ∉ U_E := fun hm ↦ hc_not_mem (by simpa [mul_assoc] using U_E.mul_mem hm (U_E.inv_mem ⟨g, rfl⟩))
    simp only [f, hg, ↓reduceDIte]; rw [show invι (c_F * (c_F * ι g)) (hc_mul_mem hg) = g from hι_inj (by rw [hinv_spec, ← mul_assoc, hc_sq, one_mul])]
  have h_coset (h : Gal(New.Ω/F)) : (∃ g, h = ι g) ∨ ∃ g, h = c_F * ι g := by
    by_cases hh : h ∈ U_E
    · exact .inl ⟨invι h hh, (hinv_spec hh).symm⟩
    · obtain ⟨g, hg⟩ := hc_mul_mem hh; exact .inr ⟨g, by rw [hg, ← mul_assoc, hc_sq, one_mul]⟩
  have hf_mul (h₁ h₂ : Gal(New.Ω/F)) : f (h₁ * h₂) = f h₁ + f h₂ := by
    rcases h_coset h₁ with ⟨g₁, rfl⟩ | ⟨g₁, rfl⟩ <;> rcases h_coset h₂ with ⟨g₂, rfl⟩ | ⟨g₂, rfl⟩
    · rw [← map_mul, hf_ι, hf_ι, hf_ι, New.QZChar.apply_mul]
    · rw [← mul_assoc, h_conj_symm, mul_assoc, ← map_mul, hf_cι, hf_ι, hf_cι, New.QZChar.apply_mul, hξ_symm]
    · rw [mul_assoc, ← map_mul, hf_cι, hf_cι, hf_ι, New.QZChar.apply_mul]
    · simp only [mul_assoc]; rw [← mul_assoc (ι g₁), h_conj_symm]; simp only [mul_assoc]
      rw [← mul_assoc c_F c_F, hc_sq, one_mul, ← map_mul, hf_ι, hf_cι, hf_cι, New.QZChar.apply_mul, hξ_symm]
  have hf_cont : Continuous f := by
    let φ : Gal(New.Ω/F) →* Multiplicative New.QZ := MonoidHom.mk' (fun h ↦ Multiplicative.ofAdd (f h)) fun a b ↦ by simp [hf_mul, ofAdd_add]
    have h_sub : (New.QZChar.ker ξ).map ι ≤ φ.ker := by
      rintro _ ⟨g, hg, rfl⟩; change Multiplicative.ofAdd (f (ι g)) = 1; rw [hf_ι, (New.QZChar.mem_ker_iff_val_eq_zero ξ g).mp hg]; rfl
    have h_map_open : IsOpen (((New.QZChar.ker ξ).map ι : Subgroup Gal(New.Ω/F)) : Set Gal(New.Ω/F)) := by
      rw [Subgroup.coe_map]; exact (New.isOpenEmbedding_galois_restrict (K := F) (L := E) ι fun _ _ ↦ rfl).isOpenMap _ (New.QZChar.isOpen_ker ξ)
    exact (continuous_of_discreteTopology (f := (Multiplicative.toAdd : Multiplicative New.QZ → New.QZ))).comp
      (φ.continuous_of_isOpen_ker (Subgroup.isOpen_mono h_sub h_map_open))
  let η : New.QZChar Gal(New.Ω/F) := ⟨f, hf_cont, fun g h ↦ by simpa using hf_mul g h⟩
  refine ⟨η, Subtype.ext (funext fun g ↦ ?_), hf_ι, fun x hx ↦ ?_⟩
  · have hξp (k : Gal(New.Ω/E)) : p • ξ.val k = 0 := by simpa using congrFun (congrArg Subtype.val hp_pow) k
    change p • f g = 0; rcases h_coset g with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp [hf_ι, hf_cι, hξp]
  · refine hx c_F ((New.QZChar.mem_ker_iff_val_eq_zero η c_F).mpr ?_)
    change f c_F = 0; rw [show c_F = c_F * ι 1 by simp, hf_cι]; exact (New.QZChar.mem_ker_iff_val_eq_zero ξ 1).mp (one_mem _)

omit [NumberField.IsTotallyReal F] in
lemma range_localNormAt_eq {L : Type} [Field L] [NumberField L] [Algebra F L]
    [Algebra L New.Ω] [IsScalarTower F L New.Ω] (η : New.QZChar Gal(New.Ω/F)) [New.IsProGalois (New.QZChar.ker η) L New.Ω]
    {u : New.FinPlace F} {w : New.FinPlace L} (hw : w.below F = u) {A : New.ClosurePlace}
    (hAw : New.IsPlaceOver A w) (hAu : New.IsPlaceOver A u) (H : Subgroup (New.LocField u)ˣ)
    (hη_art : ∀ z : (New.LocField u)ˣ, New.QZChar.abelianLift η (New.artinAt Gal(New.Ω/F) u z) = 1 ↔ z ∈ H) :
    (localNormAt hw).range = H := by
  subst hw; let Γ_L := New.QZChar.ker η; let A1 := A.comap (1 : New.Ω →+* New.Ω)
  have hA1 : A1 = A := SetLike.ext fun _ ↦ Iff.rfl
  have h_compat := hAw.localArtin_localNorm (k := F) (Γ := Γ_L) (Γ' := Gal(New.Ω/F))
    Γ_L.subtype (1 : New.Ω →+* New.Ω) (fun _ _ ↦ rfl) (IsScalarTower.algebraMap_apply F L New.Ω)
  have hAu1 : New.IsPlaceOver A1 (w.below F) := hA1.symm ▸ hAu
  ext z; simp only [MonoidHom.mem_range, localNormAt]; constructor
  · rintro ⟨y, rfl⟩; obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (New.localArtin Γ_L A w y)
    rw [← hη_art, hAu1.artinAt_eq_of_localArtin_eq (h_compat.localArtin_localNorm hg.symm)]
    exact (New.QZChar.mem_ker_iff_val_eq_zero η g.1.1).mp g.1.2
  · intro hz; let η_dec := New.QZChar.comap (New.subgroupIncl (New.decompGroup Gal(New.Ω/F) A1)) η
    have h_ker_eq : ∀ g' : New.decompGroup Gal(New.Ω/F) A1, η_dec.val g' = 0 ↔ ∃ g : New.decompGroup Γ_L A, Γ_L.subtype g.1 = g'.1 := fun g' ↦ by
      rw [← New.QZChar.mem_ker_iff_val_eq_zero]
      exact ⟨fun hg' ↦ ⟨⟨⟨g'.1, hg'⟩, hA1 ▸ g'.2⟩, rfl⟩, fun ⟨g, hg⟩ ↦ by change g'.1 ∈ Γ_L; rw [← hg]; exact g.1.2⟩
    have h_art1 : New.QZChar.abelianLift η_dec (New.localArtin Gal(New.Ω/F) A1 (w.below F) z) = 1 := by
      rw [← hAu1.abelianLift_artinAt η z]; exact (hη_art z).mpr hz
    exact h_compat.exists_localNorm_eq h_ker_eq h_art1

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
lemma q_eq_of_uniformizer_mem_range {L : Type} [Field L] [NumberField L] [Algebra F L]
    {u : New.FinPlace F} {w : New.FinPlace L} (hw : w.below F = u) {x : (New.LocField u)ˣ}
    (hx : Valued.v x.val = WithZero.exp (-1)) (hx_range : x ∈ (localNormAt hw).range) : w.q = u.q := by
  subst hw; obtain ⟨y, hy⟩ := hx_range; let f_w : ℕ := w.asIdeal.inertiaDeg (𝓞 F)
  have hq_pow : (w.below F).q ^ f_w = w.q := (w.below F).asIdeal.absNorm_pow_inertiaDeg w.asIdeal
  have hv_pow := New.v_localNorm (K := F) (w := w) (f := f_w) hq_pow y
  change New.localNorm F w y = x at hy; rw [hy, hx] at hv_pow
  have hlog := congrArg WithZero.log hv_pow; simp only [WithZero.log_exp, WithZero.log_pow, nsmul_eq_mul] at hlog
  have hdvd : (f_w : ℤ) ∣ (1 : ℤ) := ⟨-(Valued.v y.val).log, by linarith⟩
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, Int.natCast_dvd] at hdvd; rw [← hq_pow, Nat.eq_one_of_dvd_one hdvd, pow_one]

end TotallyRealOddPrimeHelpers

end Lib.HilbertGalois.BaseChange
