module

public import Lib.ClassField.Avatar.HeckeBaseChange
public import Lib.PadicHodge.Characters
import Lib.ClassField.Places.TameInertia
import Lib.PadicHodge.Crystalline.HodgeTateJumps
import Lib.PadicHodge.Crystalline.Regularity
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Negative constant-type CM avatar local-global compatibility

For any CM field `E` (without requiring a chosen `CMType E`):
1. `carayolNormPowChar`: `x ↦ |x|_f^m` as `New.AlgHeckeChar E`.
2. `carayolNormPowChar_avatar_eq_cyclotomic` & `algHeckeChar_avatar_mul`:
   `(|·|_f^m).avatar = cyclotomicCharIn ^ m` and `(θ₁ * θ₂).avatar = θ₁.avatar * θ₂.avatar`.
3. `carayol_avatar_away_from_ell` & `carayol_avatar_negConstType_local_props`:
   for any `ω : New.AlgHeckeChar E` unramified at `w` with constant nonpositive infinity type
   `-(d_w : ℤ)` on all embeddings inducing `w`, `ω.avatar` is good (unramified/crystalline), has
   exact jumps `{-ω.infinityType τ}`, and satisfies `PolyKillsAt (X - C (ιℓ (ω ϖ_w)))` at every
   `A` over `w`.
-/

@[expose] public section

noncomputable section

open NumberField Polynomial
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

/-- Norm-power algebraic Hecke character `x ↦ |x|_f^m` of infinity type `m` on any CM field `E`. -/
def carayolNormPowChar (E : Type) [Field E] [NumberField E] [IsCMField E] (m : ℕ) :
    New.AlgHeckeChar E :=
  let φ : (New.𝔸f E)ˣ →* ℂˣ :=
    { toFun := fun x ↦ Units.mk0 ((New.finIdeleAbs x : ℂ) ^ m)
        (pow_ne_zero m (Complex.ofReal_ne_zero.mpr (New.ideleAbs_pos (x := New.finIdeleIncl x)).ne'))
      map_one' := Units.ext (by simp)
      map_mul' := fun x y ↦ Units.ext (by simp [map_mul, mul_pow]) }
  ⟨(φ, Multiplicative.ofAdd (fun _ : E →+* ℂ ↦ (m : ℤ))), by
    classical
    refine ⟨Subgroup.isOpen_mono (H₁ := New.idelesUnitOff ∅) (fun x hx ↦ Units.ext <| by
        change ((New.finIdeleAbs x : ℂ) ^ m) = 1
        rw [show New.finIdeleAbs x = 1 from New.ideleAbs_finIdeleIncl_eq_one hx]; simp)
      (New.isOpen_idelesUnitOff ∅), fun a ↦ ?_⟩
    change ((New.finIdeleAbs (New.principalIdele a) : ℂ) ^ m) = ∏ σ : E →+* ℂ, σ a.val ^ (-(m : ℤ))
    have hprod : (Algebra.norm ℚ a.val : ℂ) = ∏ σ : E →+* ℂ, σ a.val := by
      calc (Algebra.norm ℚ a.val : ℂ) = ∏ σ : E →ₐ[ℚ] ℂ, σ a.val := by
            simpa using Algebra.norm_eq_prod_embeddings ℚ ℂ a.val
        _ = ∏ σ : E →+* ℂ, σ a.val :=
            Fintype.prod_equiv (RingHom.equivRatAlgHom E ℂ).symm _ _ (fun _ ↦ rfl)
    have hnorm_pos : (0 : ℚ) < Algebra.norm ℚ a.val := by
      have hpos_r : (0 : ℝ) < ∏ w : InfinitePlace E, Complex.normSq (w.embedding a.val) :=
        Finset.prod_pos fun w _ ↦ Complex.normSq_pos.mpr
          ((map_ne_zero_iff _ w.embedding.injective).mpr a.ne_zero)
      have hprod_eq : (∏ σ : E →+* ℂ, σ a.val) =
          (∏ w : InfinitePlace E, (Complex.normSq (w.embedding a.val) : ℂ)) := by
        rw [← Finset.prod_fiberwise (Finset.univ : Finset (E →+* ℂ)) InfinitePlace.mk (fun σ ↦ σ a.val)]
        refine Finset.prod_congr rfl fun w _ ↦ ?_
        have hcm : InfinitePlace.IsComplex w := IsTotallyComplex.isComplex w
        have hne : ComplexEmbedding.conjugate w.embedding ≠ w.embedding :=
          (InfinitePlace.isReal_iff.not.mp (InfinitePlace.not_isReal_iff_isComplex.mpr hcm))
        have hset : Finset.univ.filter (fun σ : E →+* ℂ ↦ InfinitePlace.mk σ = w) =
            {w.embedding, ComplexEmbedding.conjugate w.embedding} := by
          ext σ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          conv_lhs => rw [← InfinitePlace.mk_embedding w]
          rw [InfinitePlace.mk_eq_iff]
          exact or_congr Iff.rfl ⟨fun h ↦ by rw [← h]; ext x; simp [ComplexEmbedding.conjugate],
            fun h ↦ by rw [h]; ext x; simp [ComplexEmbedding.conjugate]⟩
        rw [hset, Finset.prod_pair hne.symm]
        change w.embedding a.val * (starRingEnd ℂ) (w.embedding a.val) = _
        exact Complex.mul_conj _
      have hreal : ((Algebra.norm ℚ a.val : ℝ) : ℂ) =
          ((∏ w : InfinitePlace E, Complex.normSq (w.embedding a.val) : ℝ) : ℂ) := by
        rw [Complex.ofReal_ratCast, hprod, hprod_eq, Complex.ofReal_prod]
      have hreal' : (Algebra.norm ℚ a.val : ℝ) = ∏ w : InfinitePlace E, Complex.normSq (w.embedding a.val) :=
        Complex.ofReal_injective hreal
      exact_mod_cast (hreal' ▸ hpos_r)
    have hfin : (New.finIdeleAbs (New.principalIdele a) : ℂ) = (∏ σ : E →+* ℂ, σ a.val)⁻¹ := by
      rw [New.finIdeleAbs_principalIdele, abs_of_pos hnorm_pos, Complex.ofReal_ratCast,
        Rat.cast_inv, hprod]
    rw [hfin, ← Finset.prod_inv_distrib, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun σ _ ↦ by rw [zpow_neg, zpow_natCast, inv_pow]⟩

theorem carayolNormPowChar_avatar_eq_cyclotomic {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {E : Type} [Field E] [New.EmbeddedNumberField E] [IsCMField E] (m : ℕ) :
    New.AlgHeckeChar.avatar (carayolNormPowChar E m) =
      New.cyclotomicCharIn (PadicAlgCl ℓ) New.Ω ℓ ^ m := by
  have hdense : Dense {g : Gal(New.Ω / E) |
      New.AlgHeckeChar.avatar (carayolNormPowChar E m) g =
        (New.cyclotomicCharIn (PadicAlgCl ℓ) New.Ω ℓ ^ m) g} :=
    New.dense_of_mostFrobenii <| New.eventually_mostFrobenii
      ((New.finite_natCast_mem (K := E) ℓ).eventually_cofinite_notMem) fun y hyℓ ↦ by
        have hunr : New.CharUnramifiedAt (carayolNormPowChar E m).val.1 y.place := fun u hu ↦
          Units.ext <| by
            change ((New.finIdeleAbs (New.locIdele y.place u) : ℂ) ^ m) = 1
            rw [show New.finIdeleAbs (New.locIdele y.place u) = 1 from
              New.ideleAbs_finIdeleIncl_eq_one (New.locIdele_mem_idelesUnitOff hu)]; simp
        apply Units.ext
        rw [New.AlgHeckeChar.avatar_frob (θ := carayolNormPowChar E m)
          y.isPlaceOver hyℓ hunr y.isFrob_inv]
        have hq_val : New.heckeCoeff (carayolNormPowChar E m).val.1 ∅ y.place = (y.place.q : ℂ)⁻¹ ^ m := by
          simp only [New.heckeCoeff, Set.indicator_of_mem (show y.place ∈ (∅ : Set _)ᶜ from Set.notMem_empty _),
            carayolNormPowChar]
          change ((New.finIdeleAbs (New.locIdele y.place (New.uniformizer y.place)) : ℂ) ^ m) = _
          rw [New.finIdeleAbs_locIdele, New.norm_locField_eq_q_zpow (New.uniformizer y.place).ne_zero,
            New.v_uniformizer]; simp
        rw [hq_val, map_pow, map_inv₀, map_natCast]
        have hcyc : ((New.cyclotomicCharIn (PadicAlgCl ℓ) New.Ω ℓ) y.frob⁻¹).val = (y.place.q : PadicAlgCl ℓ) := by
          have h1 : y.valuationSubring.valuation ℓ = 1 :=
            y.isPlaceOver.valuation_natCast_eq_one_iff.mpr hyℓ
          rw [show ((New.cyclotomicCharIn (PadicAlgCl ℓ) New.Ω ℓ) y.frob⁻¹).val =
            algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (New.cyclotomicChar New.Ω ℓ y.frob⁻¹) from rfl,
            y.isFrob_inv.cyclotomicChar_eq ℓ h1]; simp
        change _ = (((New.cyclotomicCharIn (PadicAlgCl ℓ) New.Ω ℓ) y.frob).val) ^ m
        rw [show ((New.cyclotomicCharIn (PadicAlgCl ℓ) New.Ω ℓ) y.frob).val =
            (((New.cyclotomicCharIn (PadicAlgCl ℓ) New.Ω ℓ) y.frob⁻¹).val)⁻¹ from by
          rw [map_inv, Units.val_inv_eq_inv_val, inv_inv], hcyc]
  exact MonoidHom.ext (congrFun (Continuous.ext_on hdense (by fun_prop) (by fun_prop) fun _ hg ↦ hg))

theorem algHeckeChar_avatar_mul {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {E : Type} [Field E] [New.EmbeddedNumberField E] [IsCMField E]
    (θ₁ θ₂ : New.AlgHeckeChar E) :
    New.AlgHeckeChar.avatar (θ₁ * θ₂) =
      New.AlgHeckeChar.avatar θ₁ * New.AlgHeckeChar.avatar θ₂ :=
  map_mul New.AlgHeckeChar.avatar θ₁ θ₂

/-- Away from `ℓ`, an unramified algebraic Hecke character's avatar is trivial on inertia and
takes value `ιℓ (ω (locIdele w ϖ_w))` on geometric Frobenius. -/
theorem carayol_avatar_away_from_ell {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {E : Type} [Field E] [New.EmbeddedNumberField E] [IsCMField E]
    (ω : New.AlgHeckeChar E) {w : New.FinPlace E} (hℓ : (ℓ : 𝓞 E) ∉ w.asIdeal)
    (hunr : New.CharUnramifiedAt ω.val.1 w) {A : New.ClosurePlace} (hA : New.IsPlaceOver A w) :
    (∀ g ∈ New.inertiaGroup Gal(New.Ω / E) A, New.AlgHeckeChar.avatar ω g = 1) ∧
      (∀ s : Gal(New.Ω / E), New.IsFrob A w.q s⁻¹ →
        (New.AlgHeckeChar.avatar ω s).val =
          New.ιℓ (ω.val.1 (New.locIdele w (New.uniformizer w))).val) := by
  refine ⟨fun g hg ↦ Units.ext ?_, fun s hs ↦ ?_⟩
  · obtain ⟨x, hx, hxg⟩ := hA.exists_localArtin_eq_of_mem_inertiaGroup hg
    rw [New.AlgHeckeChar.avatar_localArtin (θ := ω) hA (.inl hℓ) hxg, hunr x hx, Units.val_one, map_one]; rfl
  · simpa [New.heckeCoeff] using New.AlgHeckeChar.avatar_frob (θ := ω) hA hℓ hunr hs

/-- **Crystalline local-global compatibility for nonpositive constant-type CM avatars**:
if `ω : New.AlgHeckeChar E` is unramified at `w` and has constant infinity type `-(d_w : ℤ)`
(`d_w : ℕ`) on all embeddings inducing `w`, then `ω.avatar` is good (unramified/crystalline), has
jumps `{-ω.infinityType τ}`, and is killed by `X - ιℓ (ω ϖ_w)` at every `A` over `w`. -/
theorem carayol_avatar_negConstType_local_props {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {E : Type} [Field E] [New.EmbeddedNumberField E] [IsCMField E]
    (ω : New.AlgHeckeChar E) {w : New.FinPlace E} (d_w : ℕ)
    (hunr : New.CharUnramifiedAt ω.val.1 w)
    (htype : ∀ σ : E →+* ℂ, New.inducedPrime (p := ℓ) σ = w → ω.val.2.toAdd σ = -(d_w : ℤ))
    {A : New.ClosurePlace} (hA : New.IsPlaceOver A w) :
    New.GaloisRep.IsGoodAt (New.scalarRep (New.AlgHeckeChar.avatar ω)) A ∧
      New.GaloisRep.HasJumpsAt (New.scalarRep (New.AlgHeckeChar.avatar ω)) A
        (fun τ : E →+* ℂ ↦ {-ω.val.2.toAdd τ}) ∧
      ∀ s : Gal(New.Ω / E), New.IsFrob A w.q s⁻¹ →
        New.GaloisRep.PolyKillsAt (New.scalarRep (New.AlgHeckeChar.avatar ω)) A s
          (X - C (New.ιℓ (ω.val.1 (New.locIdele w (New.uniformizer w))).val)) := by
  let θ : New.AlgHeckeChar E := ω * carayolNormPowChar E d_w
  have hθ_type : ∀ σ : E →+* ℂ, New.inducedPrime (p := ℓ) σ = w → θ.val.2.toAdd σ = 0 := fun σ hσ ↦ by
    change ω.val.2.toAdd σ + (d_w : ℤ) = 0; rw [htype σ hσ, neg_add_cancel]
  have hθ_unr : New.CharUnramifiedAt θ.val.1 w := fun u hu ↦ by
    change ω.val.1 (New.locIdele w u) * (carayolNormPowChar E d_w).val.1 (New.locIdele w u) = 1
    rw [hunr u hu, one_mul]; apply Units.ext
    change ((New.finIdeleAbs (New.locIdele w u) : ℂ) ^ d_w) = 1
    rw [show New.finIdeleAbs (New.locIdele w u) = 1 from
      New.ideleAbs_finIdeleIncl_eq_one (New.locIdele_mem_idelesUnitOff hu)]; simp
  obtain ⟨hθ_good, hθ_jump, hθ_kill⟩ :=
    (New.GaloisRep.avatarCompatAt_of_type_eq_zero (θ := θ) hθ_type).isSphericalAbove_of_unramified hθ_unr hA
  have hθ_av : New.AlgHeckeChar.avatar θ =
      New.AlgHeckeChar.avatar ω * New.cyclotomicCharIn (PadicAlgCl ℓ) New.Ω ℓ ^ d_w := by
    rw [algHeckeChar_avatar_mul, carayolNormPowChar_avatar_eq_cyclotomic]
  have hω_av : New.AlgHeckeChar.avatar ω =
      (New.cyclotomicCharIn (PadicAlgCl ℓ) New.Ω ℓ ^ d_w)⁻¹ * New.AlgHeckeChar.avatar θ := by
    rw [hθ_av, mul_comm, mul_inv_cancel_right]
  have hdecomp_inv [L : New.GaloisRep.PadicPlaceEmbedding E A ℓ] (g : New.decompGroup Gal(New.Ω / E) A)
      (x : Fin 1 → PadicAlgCl ℓ) :
      New.GaloisRep.decompRep (New.scalarRep (New.AlgHeckeChar.avatar θ)) A g x =
        (New.cyclotomicGp (L.toGp g) ^ (d_w : ℤ)).val •
          New.GaloisRep.decompRep (New.scalarRep (New.AlgHeckeChar.avatar ω)) A g x := by
    rw [hθ_av, mul_comm]
    simp [New.scalarRep, New.GaloisRep.PadicPlaceEmbedding.cyclotomicGp_eq_cyclotomicChar,
      mul_smul, ← map_pow, ← Units.smul_def]
  have hdecomp [L : New.GaloisRep.PadicPlaceEmbedding E A ℓ] (g : New.decompGroup Gal(New.Ω / E) A)
      (x : Fin 1 → PadicAlgCl ℓ) :
      New.GaloisRep.decompRep (New.scalarRep (New.AlgHeckeChar.avatar ω)) A g x =
        (New.cyclotomicGp (L.toGp g) ^ (-(d_w : ℤ))).val •
          New.GaloisRep.decompRep (New.scalarRep (New.AlgHeckeChar.avatar θ)) A g x := by
    rw [hdecomp_inv, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
      Units.val_one, one_smul]
  refine ⟨⟨fun hℓ s hs ↦ ?_, hθ_good.2.tate_twist (-(d_w : ℤ)) hdecomp⟩, ?_, fun s hs ↦ ?_⟩
  · have hcyc1 : New.cyclotomicChar New.Ω ℓ s = 1 := New.cyclotomicChar_eq_one_of_mem_inertiaGroup ℓ hs hℓ
    have hθ1 := hθ_good.1 hℓ s hs
    rw [hω_av]; simpa [New.scalarRep, hcyc1] using hθ1
  · intro L γ g hg u
    have h2 := @hθ_jump L γ g hg (u - (d_w : ℤ))
    have h3 : New.Period.jump (New.GaloisRep.decompRep (New.scalarRep (New.AlgHeckeChar.avatar ω)) A) γ u =
        New.Period.jump (New.GaloisRep.decompRep (New.scalarRep (New.AlgHeckeChar.avatar θ)) A) γ (u - (d_w : ℤ)) :=
      (New.Period.jump_twist_cyclotomicGp (c := (d_w : ℤ)) (γ := γ) (u := u) (hdecomp_inv (L := L))).symm
    rw [h3]; change _ = New.Period.jump (New.GaloisRep.decompRep
      ((Matrix.GeneralLinearGroup.scalar (Fin 1)).comp (New.AlgHeckeChar.avatar θ)) A) γ (u - (d_w : ℤ))
    rw [← h2]; simp only [θ, Multiset.count_singleton]
    congr 1; apply propext
    change (u = -ω.val.2.toAdd _) ↔ (u - (d_w : ℤ) = -(ω.val.2.toAdd _ + (d_w : ℤ))); omega
  · set c : ℂ := (ω.val.1 (New.locIdele w (New.uniformizer w))).val
    have hθ_coeff : New.heckeCoeff θ.val.1 ∅ w = (w.q : ℂ)⁻¹ ^ d_w * c := by
      simp only [New.heckeCoeff, Set.indicator_of_mem (show w ∈ (∅ : Set _)ᶜ from Set.notMem_empty _),
        θ, c, carayolNormPowChar]
      change (ω.val.1 (New.locIdele w (New.uniformizer w))).val *
        ((New.finIdeleAbs (New.locIdele w (New.uniformizer w)) : ℂ) ^ d_w) = _
      rw [New.finIdeleAbs_locIdele, New.norm_locField_eq_q_zpow (New.uniformizer w).ne_zero,
        New.v_uniformizer]; simp [mul_comm]
    obtain ⟨h_away, h_above⟩ := hθ_kill s hs
    refine ⟨fun hℓ ↦ ?_, @fun L hs_dec k hk ↦ ?_⟩
    · have hcyc : (w.q : PadicAlgCl ℓ) = algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (New.cyclotomicChar New.Ω ℓ s⁻¹) := by
        rw [hs.cyclotomicChar_eq ℓ hℓ]; simp
      have hθs : (New.AlgHeckeChar.avatar θ s).val = New.ιℓ ((w.q : ℂ)⁻¹ ^ d_w * c) := by
        have := h_away hℓ; rw [hθ_coeff] at this
        simpa [sub_eq_zero, New.scalarRep, Matrix.algebraMap_eq_diagonal, funext_iff] using this
      have hωs : (New.AlgHeckeChar.avatar ω s).val = New.ιℓ c := by
        rw [hω_av]
        simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.pow_apply, Units.val_mul,
          Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
        rw [show ((New.cyclotomicCharIn (PadicAlgCl ℓ) New.Ω ℓ) s).val = (w.q : PadicAlgCl ℓ)⁻¹ by
          rw [← inv_inv s, map_inv, Units.val_inv_eq_inv_val]; exact congrArg (·⁻¹) hcyc.symm,
          inv_pow, inv_inv, hθs, map_mul, map_pow, map_inv₀, map_natCast, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (lt_trans zero_lt_one w.one_lt_q).ne' : (w.q : PadicAlgCl ℓ) ≠ 0),
          one_pow, one_mul]
      simp [New.scalarRep, Matrix.algebraMap_eq_diagonal, hωs]
    · have h_frob : New.IsFrob (New.intQpBar ℓ) w.q (L.toGp ⟨s, hs_dec⟩)⁻¹ := by
        rwa [← map_inv, L.isFrob_iff]
      have hq_pow : w.q = ℓ ^ k := New.Period.IsWeilPair.eq_pow_of_isFrob hk h_frob
      obtain ⟨h_pcr, h_killed⟩ := h_above hk
      refine ⟨h_pcr.tate_twist (-(d_w : ℤ)) hdecomp, ?_⟩
      rw [New.Period.linearFrob_twist_cyclotomicGp (h := h_pcr) (hs := hk) d_w hdecomp]
      have hlin : New.Period.linearFrob (New.GaloisRep.decompRep
          ((Matrix.GeneralLinearGroup.scalar (Fin 1)).comp (New.AlgHeckeChar.avatar θ)) A) ⟨s, hs_dec⟩ k =
          New.Period.coeffEnd (PadicAlgCl ℓ) _ (New.ιℓ ((w.q : ℂ)⁻¹ ^ d_w * c)) := by
        rw [hθ_coeff, eval₂_sub, eval₂_X, eval₂_C, sub_eq_zero] at h_killed
        exact h_killed
      rw [hlin, eval₂_sub, eval₂_X, eval₂_C]
      rw [show (ℓ : New.Period.Bmax (p := ℓ)) ^ (k * d_w) •
          New.Period.coeffEnd (PadicAlgCl ℓ) (Fin 1 → PadicAlgCl ℓ) (New.ιℓ ((w.q : ℂ)⁻¹ ^ d_w * c)) =
          New.Period.coeffEnd (PadicAlgCl ℓ) (Fin 1 → PadicAlgCl ℓ) (New.ιℓ c) by
        rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← map_nsmul, nsmul_eq_mul, Nat.cast_pow]
        congr 1
        rw [map_mul, map_pow, map_inv₀, map_natCast, hq_pow, Nat.cast_pow, ← inv_pow, ← pow_mul,
          ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero : (ℓ : PadicAlgCl ℓ) ≠ 0),
          one_pow, one_mul],
        sub_self]

end Lib.HilbertGalois.Carayol
