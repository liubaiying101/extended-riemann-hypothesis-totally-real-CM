module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoCentral
public import Lib.HilbertGalois.Carayol.CarayolSimilAvatarCompat
public import Lib.HilbertGalois.Carayol.CarayolSimilCMTypeSheet
import Lib.HilbertGalois.Carayol.CarayolSimilCharExtAux

/-!
# `η_E`-Untwisting Character & Positive Constant-Type Avatar Compatibility

Constructs the integral-Hecke untwisting character
`η_E := (cmStarAlgHeckeChar χ_base) * ((χ_base|_K)^star.baseChange)⁻¹ * |·|_E^{-M_det}`
and establishes:
1. `carayol_avatar_posConstType_local_props`: crystalline local-global compatibility for
   nonnegative constant-type CM avatars (`+(d_w : ℤ)`).
2. `carayolRestrictToQuadField`: restriction of `χ : AlgHeckeChar (cmCompositum F d)` to `K = ℚ(√-d)`.
3. `carayolEtaUntwistChar_type_cmEmbAt` & `carayolEtaUntwistChar_type_conj`: exact infinity types
   `-w.detPow τ` on `cmEmbAt τ` (`M_det` cancels!) and `(2 - w.k τ - w.detPow τ) + ∑ (w.k τ' - 2)`
   on `star ∘ cmEmbAt τ`.
4. `starHalfPlaces_iff_below_K`: identifies `carayolStarHalfPlaces p b` with `{w' | w'.below K = star (wE.below K)}`.
-/

@[expose] public section

noncomputable section

open NumberField Polynomial
open scoped NumberField Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section PosConstTypeAvatar

/-- **Crystalline local-global compatibility for nonnegative constant-type CM avatars**:
if `ω : New.AlgHeckeChar E` is unramified at `w` and has constant infinity type `+(d_w : ℤ)`
(`d_w : ℕ`) on all embeddings inducing `w`, then `ω.avatar` is good (unramified/crystalline), has
jumps `{-ω.infinityType τ}`, and is killed by `X - ιℓ (ω ϖ_w)` at every `A` over `w`. -/
theorem carayol_avatar_posConstType_local_props {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {E : Type} [Field E] [New.EmbeddedNumberField E] [IsCMField E]
    (ω : New.AlgHeckeChar E) {w : New.FinPlace E} (d_w : ℕ)
    (hunr : New.CharUnramifiedAt ω.val.1 w)
    (htype : ∀ σ : E →+* ℂ, New.inducedPrime (p := ℓ) σ = w → ω.val.2.toAdd σ = (d_w : ℤ))
    {A : New.ClosurePlace} (hA : New.IsPlaceOver A w) :
    New.GaloisRep.IsGoodAt (New.scalarRep (New.AlgHeckeChar.avatar ω)) A ∧
      New.GaloisRep.HasJumpsAt (New.scalarRep (New.AlgHeckeChar.avatar ω)) A
        (fun τ : E →+* ℂ ↦ {-ω.val.2.toAdd τ}) ∧
      ∀ s : Gal(New.Ω / E), New.IsFrob A w.q s⁻¹ →
        New.GaloisRep.PolyKillsAt (New.scalarRep (New.AlgHeckeChar.avatar ω)) A s
          (X - C (New.ιℓ (ω.val.1 (New.locIdele w (New.uniformizer w))).val)) := by
  let θ : New.AlgHeckeChar E := ω * (carayolNormPowChar E d_w)⁻¹
  have hθ_type : ∀ σ : E →+* ℂ, New.inducedPrime (p := ℓ) σ = w → θ.val.2.toAdd σ = 0 := fun σ hσ ↦ by
    change ω.val.2.toAdd σ + -(d_w : ℤ) = 0; rw [htype σ hσ, add_neg_cancel]
  have hθ_unr : New.CharUnramifiedAt θ.val.1 w := fun u hu ↦ by
    change ω.val.1 (New.locIdele w u) * ((carayolNormPowChar E d_w).val.1 (New.locIdele w u))⁻¹ = 1
    rw [hunr u hu, one_mul, inv_eq_one]; apply Units.ext
    change ((New.finIdeleAbs (New.locIdele w u) : ℂ) ^ d_w) = 1
    rw [show New.finIdeleAbs (New.locIdele w u) = 1 from
      New.ideleAbs_finIdeleIncl_eq_one (New.locIdele_mem_idelesUnitOff hu)]; simp
  obtain ⟨hθ_good, hθ_jump, hθ_kill⟩ :=
    (New.GaloisRep.avatarCompatAt_of_type_eq_zero (θ := θ) hθ_type).isSphericalAbove_of_unramified hθ_unr hA
  have hω_av : New.AlgHeckeChar.avatar ω =
      New.cyclotomicCharIn (PadicAlgCl ℓ) New.Ω ℓ ^ d_w * New.AlgHeckeChar.avatar θ := by
    have h1 : New.AlgHeckeChar.avatar θ =
        New.AlgHeckeChar.avatar ω * (New.cyclotomicCharIn (PadicAlgCl ℓ) New.Ω ℓ ^ d_w)⁻¹ := by
      rw [show θ = ω * (carayolNormPowChar E d_w)⁻¹ from rfl, map_mul, map_inv,
        carayolNormPowChar_avatar_eq_cyclotomic]
    rw [h1, mul_comm (New.AlgHeckeChar.avatar ω), ← mul_assoc, mul_inv_cancel, one_mul]
  rw [hω_av]
  refine ⟨New.isGoodAt_scalarRep_cyclotomicCharIn_pow_mul _ A d_w hθ_good, ?_, ?_⟩
  · refine New.hasJumpsAt_scalarRep_cyclotomicCharIn_pow_mul
      (New.AlgHeckeChar.avatar θ) A d_w (fun τ ↦ -ω.val.2.toAdd τ) ?_
    have hfun : (fun τ : E →+* ℂ ↦ ({-ω.val.2.toAdd τ + (d_w : ℤ)} : Multiset ℤ)) =
        (fun τ : E →+* ℂ ↦ ({-θ.val.2.toAdd τ} : Multiset ℤ)) := by
      funext τ; congr 1
      change -ω.val.2.toAdd τ + (d_w : ℤ) = -(ω.val.2.toAdd τ + -(d_w : ℤ)); omega
    rw [hfun]; exact hθ_jump
  · intro s hs
    have hθ_val : (θ.val.1 (New.locIdele w (New.uniformizer w)) : ℂ) =
        (w.q : ℂ) ^ d_w * (ω.val.1 (New.locIdele w (New.uniformizer w)) : ℂ) := by
      change (ω.val.1 (New.locIdele w (New.uniformizer w)) : ℂ) *
          (((New.finIdeleAbs (New.locIdele w (New.uniformizer w)) : ℂ) ^ d_w)⁻¹) = _
      rw [New.finIdeleAbs_locIdele, New.norm_locField_eq_q_zpow (New.uniformizer w).ne_zero,
        New.v_uniformizer]; simp [mul_comm]
    have hq_ne : w.q ≠ 0 := (lt_trans zero_lt_one w.one_lt_q).ne'
    have hkill_θ := hθ_kill s hs
    have hθ_c : New.heckeCoeff θ.val.1 ∅ w = (θ.val.1 (New.locIdele w (New.uniformizer w)) : ℂ) := by
      simp [New.heckeCoeff]
    have hmap : New.ιℓ ((w.q : ℂ) ^ d_w * (ω.val.1 (New.locIdele w (New.uniformizer w)) : ℂ)) =
        (w.q : PadicAlgCl ℓ) ^ d_w * New.ιℓ (ω.val.1 (New.locIdele w (New.uniformizer w)) : ℂ) := by
      rw [map_mul, map_pow, map_natCast]
    rw [hθ_c, hθ_val, hmap] at hkill_θ
    exact New.polyKillsAt_scalarRep_cyclotomicCharIn_pow_mul _ A d_w s w.q _ hq_ne hs hkill_θ

end PosConstTypeAvatar

section EtaUntwistChar

variable {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]

lemma quadField_emb_eq_or_conj (σ : New.QuadField d →+* ℂ) :
    σ = (New.QuadField d).val.toRingHom ∨ σ = (starRingEnd ℂ).comp (New.QuadField d).val.toRingHom := by
  have hmk : InfinitePlace.mk σ = InfinitePlace.mk (New.QuadField d).val.toRingHom := Subsingleton.elim _ _
  rcases InfinitePlace.mk_eq_iff.mp hmk with h | h
  · exact Or.inl h
  · refine Or.inr (RingHom.ext fun x ↦ ?_)
    have hx := congrArg (fun f : New.QuadField d →+* ℂ ↦ starRingEnd ℂ (f x)) h
    simpa [ComplexEmbedding.conjugate] using hx

omit [NumberField F] [IsTotallyReal F] [IsCMField (cmCompositum F d)] in
lemma quadFieldToCompositum_sqrtNegD :
    quadFieldToCompositum F d (New.QuadField.sqrtNegD d) = sqrtNegDGen F d := by
  let pb := IntermediateField.adjoin.powerBasis (New.QuadField.isIntegral_I_mul_sqrt d)
  change (New.QuadField.embOfSqrt d (sqrtNegDGen_sq F d)) pb.gen = sqrtNegDGen F d
  exact pb.lift_gen _ _

lemma cmEmbAt_comp_quadField (τ : InfinitePlace F) :
    (cmEmbAt F d τ).comp (quadFieldToCompositum F d).toRingHom = (New.QuadField d).val.toRingHom := by
  rcases quadField_emb_eq_or_conj ((cmEmbAt F d τ).comp (quadFieldToCompositum F d).toRingHom) with h | h
  · exact h
  · exfalso
    have h1 : cmEmbAt F d τ (quadFieldToCompositum F d (New.QuadField.sqrtNegD d)) =
        Complex.I * (Real.sqrt d : ℂ) := by
      rw [quadFieldToCompositum_sqrtNegD]; exact (cmEmbAt_spec d τ).2.1
    have h2 : ((starRingEnd ℂ).comp (New.QuadField d).val.toRingHom) (New.QuadField.sqrtNegD d) =
        -(Complex.I * (Real.sqrt d : ℂ)) := by simp
    have heq := (congrArg (fun f : New.QuadField d →+* ℂ ↦ f (New.QuadField.sqrtNegD d)) h).symm.trans h1
    rw [h2] at heq
    have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Fact.out : d.Prime).pos
    have h0 : Complex.I * (Real.sqrt d : ℂ) = 0 := by linear_combination -heq / 2
    exact (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hd).ne')) h0

lemma quadField_val_ne_conj :
    (New.QuadField d).val.toRingHom ≠ (starRingEnd ℂ).comp (New.QuadField d).val.toRingHom := fun h ↦ by
  have heq := congrArg (fun f : New.QuadField d →+* ℂ ↦ f (New.QuadField.sqrtNegD d)) h
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IntermediateField.coe_val,
    New.QuadField.sqrtNegD_coe, RingHom.comp_apply, map_mul, Complex.conj_I, Complex.conj_ofReal] at heq
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Fact.out : d.Prime).pos
  have h0 : Complex.I * (Real.sqrt d : ℂ) = 0 := by linear_combination heq / 2
  exact (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hd).ne')) h0

private lemma quadField_prod_emb {M : Type*} [CommMonoid M] (g : (New.QuadField d →+* ℂ) → M) :
    ∏ σ : New.QuadField d →+* ℂ, g σ =
      g (New.QuadField d).val.toRingHom * g ((starRingEnd ℂ).comp (New.QuadField d).val.toRingHom) := by
  have huniv : (Finset.univ : Finset (New.QuadField d →+* ℂ)) =
      {(New.QuadField d).val.toRingHom, (starRingEnd ℂ).comp (New.QuadField d).val.toRingHom} := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact quadField_emb_eq_or_conj σ
  rw [huniv, Finset.prod_pair (quadField_val_ne_conj (d := d))]

private lemma finset_prod_zpow_eq {ι : Type*} (s : Finset ι) {a : ℂ} (ha : a ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, a ^ f i = a ^ (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ← zpow_add₀ ha]

/-- Restriction of `χ : New.AlgHeckeChar (cmCompositum F d)` along `K = New.QuadField d ↪ E`. -/
def carayolRestrictToQuadField (χ : New.AlgHeckeChar (cmCompositum F d)) :
    New.AlgHeckeChar (New.QuadField d) :=
  let E := cmCompositum F d
  let K := New.QuadField d
  letI : Algebra K E := (quadFieldToCompositum F d).toAlgebra
  let incl : (New.𝔸f K)ˣ →* (New.𝔸f E)ˣ := Units.map (New.finAdeleIncl K E).toMonoidHom
  let n_K : (K →+* ℂ) → ℤ := fun σ ↦
    if σ = K.val.toRingHom then ∑ τ : InfinitePlace F, χ.val.2.toAdd (cmEmbAt F d τ)
    else ∑ τ : InfinitePlace F, χ.val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ))
  ⟨(χ.val.1.comp incl, Multiplicative.ofAdd n_K), by
    have hcont : Continuous incl := Units.isInducing_embedProduct.continuous_iff.mpr <|
      ((New.continuous_adeleMap _).comp (continuous_fst.comp Units.isInducing_embedProduct.continuous)).prodMk
        (MulOpposite.continuous_op.comp ((New.continuous_adeleMap _).comp
          (MulOpposite.continuous_unop.comp (continuous_snd.comp Units.isInducing_embedProduct.continuous))))
    refine ⟨χ.property.1.preimage hcont, fun e ↦ ?_⟩
    have hpr : incl (New.principalIdele e) =
        New.principalIdele (Units.map (quadFieldToCompositum F d).toRingHom.toMonoidHom e) :=
      Units.ext (New.adeleMap_algebraMap (quadFieldToCompositum F d).toRingHom e.val)
    change (χ.val.1 (incl (New.principalIdele e)) : ℂ) = ∏ σ : K →+* ℂ, σ e.val ^ (-n_K σ)
    rw [hpr, χ.property.2, cmCompositum_emb_prod_split (F := F), quadField_prod_emb (d := d)]
    have hcm (τ : InfinitePlace F) : cmEmbAt F d τ (quadFieldToCompositum F d e.val) = K.val.toRingHom e.val :=
      congrArg (fun f : K →+* ℂ ↦ f e.val) (cmEmbAt_comp_quadField (F := F) (d := d) τ)
    have h1 : (∏ τ : InfinitePlace F,
        cmEmbAt F d τ (quadFieldToCompositum F d e.val) ^ (-χ.val.2.toAdd (cmEmbAt F d τ))) =
        K.val.toRingHom e.val ^ (-n_K K.val.toRingHom) := by
      simp only [hcm, n_K, ↓reduceIte, ← Finset.sum_neg_distrib]
      exact finset_prod_zpow_eq _ ((_root_.map_ne_zero K.val.toRingHom).mpr e.ne_zero) _
    have h2 : (∏ τ : InfinitePlace F,
        ((starRingEnd ℂ).comp (cmEmbAt F d τ)) (quadFieldToCompositum F d e.val) ^
          (-χ.val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ)))) =
        ((starRingEnd ℂ).comp K.val.toRingHom) e.val ^ (-n_K ((starRingEnd ℂ).comp K.val.toRingHom)) := by
      have hcj (τ : InfinitePlace F) :
          ((starRingEnd ℂ).comp (cmEmbAt F d τ)) (quadFieldToCompositum F d e.val) =
            ((starRingEnd ℂ).comp K.val.toRingHom) e.val := by
        change starRingEnd ℂ (cmEmbAt F d τ (quadFieldToCompositum F d e.val)) = starRingEnd ℂ (K.val.toRingHom e.val)
        rw [hcm τ]
      have hne : (starRingEnd ℂ).comp K.val.toRingHom ≠ K.val.toRingHom := Ne.symm (quadField_val_ne_conj (d := d))
      simp only [hcj, n_K, hne, ↓reduceIte, ← Finset.sum_neg_distrib]
      exact finset_prod_zpow_eq _ ((_root_.map_ne_zero ((starRingEnd ℂ).comp K.val.toRingHom)).mpr e.ne_zero) _
    exact congrArg₂ (· * ·) h1 h2⟩

/-- Integral-Hecke untwisting character
`η_E := (cmStarAlgHeckeChar χ_base) * ((χ_base|_K)^star.baseChange)⁻¹ * |·|_E^{-M_det}`. -/
def carayolEtaUntwistChar (χ_base : New.AlgHeckeChar (cmCompositum F d)) (M_det : ℤ) :
    New.AlgHeckeChar (cmCompositum F d) :=
  letI : Algebra (New.QuadField d) (cmCompositum F d) := (quadFieldToCompositum F d).toAlgebra
  cmStarAlgHeckeChar χ_base *
    (New.AlgHeckeChar.baseChange (K₀ := New.QuadField d) (E := cmCompositum F d)
      (cmStarAlgHeckeChar (carayolRestrictToQuadField χ_base)))⁻¹ *
    (carayolNormPowChar (cmCompositum F d) 1) ^ (-M_det)

lemma carayolEtaUntwistChar_type_cmEmbAt (χ_base : New.AlgHeckeChar (cmCompositum F d))
    (M_det : ℤ) (hM : M_det = -∑ τ : InfinitePlace F, χ_base.val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ)))
    (τ : InfinitePlace F) :
    (carayolEtaUntwistChar χ_base M_det).val.2.toAdd (cmEmbAt F d τ) =
      χ_base.val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ)) := by
  let _ : Algebra (New.QuadField d) (cmCompositum F d) := (quadFieldToCompositum F d).toAlgebra
  have hK : (cmEmbAt F d τ).comp (algebraMap (New.QuadField d) (cmCompositum F d)) =
      (New.QuadField d).val.toRingHom := cmEmbAt_comp_quadField τ
  change χ_base.val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ)) +
    -(cmStarAlgHeckeChar (carayolRestrictToQuadField χ_base)).val.2.toAdd
      ((cmEmbAt F d τ).comp (algebraMap (New.QuadField d) (cmCompositum F d))) +
    (-M_det) * (1 : ℤ) = _
  rw [hK]
  change χ_base.val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ)) +
    -(if (starRingEnd ℂ).comp (New.QuadField d).val.toRingHom = (New.QuadField d).val.toRingHom then _ else
      ∑ τ' : InfinitePlace F, χ_base.val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ'))) +
    (-M_det) * 1 = _
  have hne : (starRingEnd ℂ).comp (New.QuadField d).val.toRingHom ≠ (New.QuadField d).val.toRingHom :=
    Ne.symm (quadField_val_ne_conj (d := d))
  simp only [hne, ↓reduceIte, hM]; ring

lemma carayolEtaUntwistChar_type_conj (χ_base : New.AlgHeckeChar (cmCompositum F d))
    (M_det : ℤ) (τ : InfinitePlace F) :
    (carayolEtaUntwistChar χ_base M_det).val.2.toAdd ((starRingEnd ℂ).comp (cmEmbAt F d τ)) =
      χ_base.val.2.toAdd (cmEmbAt F d τ) -
        ∑ τ' : InfinitePlace F, χ_base.val.2.toAdd (cmEmbAt F d τ') - M_det := by
  let _ : Algebra (New.QuadField d) (cmCompositum F d) := (quadFieldToCompositum F d).toAlgebra
  have hK : ((starRingEnd ℂ).comp (cmEmbAt F d τ)).comp
      (algebraMap (New.QuadField d) (cmCompositum F d)) =
      (starRingEnd ℂ).comp (New.QuadField d).val.toRingHom := by
    rw [RingHom.comp_assoc]; exact congrArg ((starRingEnd ℂ).comp ·) (cmEmbAt_comp_quadField τ)
  have hcc : (starRingEnd ℂ).comp ((starRingEnd ℂ).comp (cmEmbAt F d τ)) = cmEmbAt F d τ :=
    RingHom.ext fun x ↦ by simp
  have hccK : (starRingEnd ℂ).comp ((starRingEnd ℂ).comp (New.QuadField d).val.toRingHom) =
      (New.QuadField d).val.toRingHom :=
    RingHom.ext fun x ↦ by simp
  change χ_base.val.2.toAdd ((starRingEnd ℂ).comp ((starRingEnd ℂ).comp (cmEmbAt F d τ))) +
    -(cmStarAlgHeckeChar (carayolRestrictToQuadField χ_base)).val.2.toAdd
      (((starRingEnd ℂ).comp (cmEmbAt F d τ)).comp (algebraMap (New.QuadField d) (cmCompositum F d))) +
    (-M_det) * (1 : ℤ) = _
  rw [hcc, hK]
  change χ_base.val.2.toAdd (cmEmbAt F d τ) +
    -(if (starRingEnd ℂ).comp ((starRingEnd ℂ).comp (New.QuadField d).val.toRingHom) =
        (New.QuadField d).val.toRingHom
      then ∑ τ' : InfinitePlace F, χ_base.val.2.toAdd (cmEmbAt F d τ') else _) +
    (-M_det) * 1 = _
  simp only [hccK, ↓reduceIte]; ring

lemma quadFieldToCompositum_star (x : New.QuadField d) :
    star (quadFieldToCompositum F d x) = quadFieldToCompositum F d (star x) := by
  obtain ⟨τ⟩ : Nonempty (InfinitePlace F) := inferInstance
  apply (cmEmbAt F d τ).injective
  rw [New.map_star_complex]
  have hcm (y : New.QuadField d) : cmEmbAt F d τ (quadFieldToCompositum F d y) = (New.QuadField d).val y :=
    congrArg (fun f : New.QuadField d →+* ℂ ↦ f y) (cmEmbAt_comp_quadField (F := F) (d := d) τ)
  rw [hcm x, hcm (star x)]
  exact (New.QuadField.coe_star_eq_conj d x).symm

lemma starHalfPlaces_iff_below_K {p : ℕ} (hp : p.Prime) {b : ℤ}
    (_hdvd : (p : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    {wE : New.FinPlace (cmCompositum F d)} (hwE_p : (p : 𝓞 (cmCompositum F d)) ∈ wE.asIdeal)
    (hwE_β : carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)) ∈ wE.asIdeal)
    (w' : New.FinPlace (cmCompositum F d)) :
    letI : Algebra (New.QuadField d) (cmCompositum F d) := (quadFieldToCompositum F d).toAlgebra
    w' ∈ carayolStarHalfPlaces (F := F) (d := d) p b ↔ w'.below (New.QuadField d) = star (wE.below (New.QuadField d)) := by
  let _ : Algebra (New.QuadField d) (cmCompositum F d) := (quadFieldToCompositum F d).toAlgebra
  let K := New.QuadField d; let E := cmCompositum F d
  let jO : 𝓞 K →+* 𝓞 E := RingOfIntegers.mapRingHom (algebraMap K E)
  have hβK_eq : jO (New.QuadField.betaK d) = carayolHalfInt F d := by
    apply Subtype.ext
    change quadFieldToCompositum F d ((1 + New.QuadField.sqrtNegD d) / 2) = (1 + sqrtNegDGen F d) / 2
    rw [map_div₀, map_add, map_one, map_ofNat, quadFieldToCompositum_sqrtNegD]
  have hstar_O (x : 𝓞 K) : jO (star x) = star (jO x) :=
    Subtype.ext (quadFieldToCompositum_star (F := F) (d := d) x.val).symm
  have hβ_K : New.QuadField.betaK d - (b : 𝓞 K) ∈ (wE.below K).asIdeal := by
    rw [New.FinPlace.mem_comap]; change jO (New.QuadField.betaK d - (b : 𝓞 K)) ∈ wE.asIdeal
    rw [map_sub, hβK_eq, map_intCast]; exact hwE_β
  have hp_K : (p : 𝓞 K) ∈ (wE.below K).asIdeal := by
    rw [New.FinPlace.mem_comap, map_natCast]; exact hwE_p
  have hstar_mem_iff (u : New.FinPlace E) :
      star (New.QuadField.betaK d) - (b : 𝓞 K) ∈ (u.below K).asIdeal ↔
        star (carayolHalfInt F d) - (b : 𝓞 E) ∈ u.asIdeal := by
    rw [New.FinPlace.mem_comap]
    change jO (star (New.QuadField.betaK d) - (b : 𝓞 K)) ∈ u.asIdeal ↔ _
    rw [map_sub, hstar_O, hβK_eq, map_intCast]
  have hβ_K_star : star (New.QuadField.betaK d) - (b : 𝓞 K) ∈ (star (wE.below K)).asIdeal := by
    rw [New.mem_star_place, star_sub, star_star, star_intCast]; exact hβ_K
  constructor
  · rintro ⟨hpw', hst_w'⟩
    have hp_w'K : (p : 𝓞 K) ∈ (w'.below K).asIdeal := by rw [New.FinPlace.mem_comap, map_natCast]; exact hpw'
    have hst_w'K : star (New.QuadField.betaK d) - (b : 𝓞 K) ∈ (w'.below K).asIdeal :=
      (hstar_mem_iff w').mpr hst_w'
    have hnot_both (u : New.FinPlace E) (h1 : carayolHalfInt F d - (b : 𝓞 E) ∈ u.asIdeal)
        (h2 : star (carayolHalfInt F d) - (b : 𝓞 E) ∈ u.asIdeal) : False := by
      obtain ⟨u₁, u₂, hu⟩ := hcop
      have hone : (1 : 𝓞 E) ∈ u.asIdeal := by
        rw [← hu]; exact u.asIdeal.add_mem (u.asIdeal.mul_mem_left _ h1) (u.asIdeal.mul_mem_left _ h2)
      exact u.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ hone isUnit_one)
    have hne : w'.below K ≠ wE.below K := fun heq ↦
      hnot_both wE hwE_β ((hstar_mem_iff wE).mp (heq ▸ hst_w'K))
    have hst_ne : star (wE.below K) ≠ wE.below K := fun heq ↦
      hnot_both wE hwE_β ((hstar_mem_iff wE).mp (heq ▸ hβ_K_star))
    have _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨J, hlist, -⟩ := New.QuadField.prime_inert_or_eq_mul (w := wE.below K) hp_K
    have hp_st : (p : 𝓞 K) ∈ (star (wE.below K)).asIdeal := New.mem_star_place.mpr (by simpa using hp_K)
    have hJ : star (wE.below K) = J := ((hlist _).mp hp_st).resolve_left hst_ne
    exact (((hlist _).mp hp_w'K).resolve_left hne).trans hJ.symm
  · intro heq
    refine ⟨?_, (hstar_mem_iff w').mp (heq ▸ hβ_K_star)⟩
    have hp_st : (p : 𝓞 K) ∈ (star (wE.below K)).asIdeal := New.mem_star_place.mpr (by simpa using hp_K)
    rw [← heq, New.FinPlace.mem_comap, map_natCast] at hp_st; exact hp_st

end EtaUntwistChar

end Lib.HilbertGalois.Carayol
