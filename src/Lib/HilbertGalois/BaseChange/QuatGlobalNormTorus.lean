module

public import Lib.HilbertGalois.BaseChange.QuatGlobalNormLocal
import Lib.ClassField.Global.AlbertBrauerHasseNoether
import Lib.ClassField.Global.NormTheorems
import Lib.HilbertGalois.BaseChange.QuatGlobalNormEmbedding
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# CM torus embedding, cyclic Hilbert 90, and Hasse norm transfer on `L(√d) / F(√d)`

* `quadGal`, `torusEmb`, `torusEmb_globalTwistedNorm`: `L(√d) → D ⊗_F L` and twisted norms.
* `exists_div_quadGal_of_prod_eq_one`: cyclic Hilbert 90 for `L(√d) / F(√d)`.
* `exists_quadGal_prod_eq_of_local`: Hasse norm theorem for `L(√d) / F(√d)` from local `σ_loc`-norm
  hypotheses at all `σ`-fixed finite places of `L`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section Torus

/-- Lift of `σ ∈ Gal(L/F)` to `L(√d) = QuadraticAlgebra L (algebraMap F L d) 0`. -/
def quadGal {F L : Type*} [Field F] [Field L] [Algebra F L] (d : F) : (L ≃ₐ[F] L) →*
    (QuadraticAlgebra L (algebraMap F L d) 0 ≃ₐ[F] QuadraticAlgebra L (algebraMap F L d) 0) where
  toFun σ :=
    { toFun := fun z ↦ ⟨σ z.re, σ z.im⟩
      invFun := fun z ↦ ⟨σ.symm z.re, σ.symm z.im⟩
      left_inv := fun z ↦ by ext <;> simp
      right_inv := fun z ↦ by ext <;> simp
      map_mul' := fun x y ↦ by ext <;> simp
      map_add' := fun x y ↦ by ext <;> simp
      commutes' := fun r ↦ QuadraticAlgebra.ext (σ.commutes r) (map_zero σ) }
  map_one' := by ext <;> rfl
  map_mul' _ _ := by ext <;> rfl

/-- The `L`-algebra map `L(√d) → D ⊗_F L` sending `ω ↦ x - x.re`, where `d = quatImSq x`. -/
def torusEmb {F : Type*} [Field F] (D : QuatAlg F) (L : Type*) [Field L] [Algebra F L]
    (x : D.Carrier) :
    QuadraticAlgebra L (algebraMap F L (quatImSq x)) 0 →ₐ[L] (baseChangeQuat D L).Carrier where
  toFun z := ⟨z.re, z.im * algebraMap F L x.imI, z.im * algebraMap F L x.imJ,
    z.im * algebraMap F L x.imK⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' z w := by
    have key : ∀ (d' : L) (_ : d' = algebraMap F L D.a * algebraMap F L x.imI ^ 2 +
        algebraMap F L D.b * algebraMap F L x.imJ ^ 2 -
        algebraMap F L D.a * algebraMap F L D.b * algebraMap F L x.imK ^ 2)
        (z w : QuadraticAlgebra L d' 0),
        (⟨(z * w).re, (z * w).im * algebraMap F L x.imI, (z * w).im * algebraMap F L x.imJ,
          (z * w).im * algebraMap F L x.imK⟩ : ℍ[L, algebraMap F L D.a, algebraMap F L D.b]) =
        ⟨z.re, z.im * algebraMap F L x.imI, z.im * algebraMap F L x.imJ,
          z.im * algebraMap F L x.imK⟩ * ⟨w.re, w.im * algebraMap F L x.imI,
          w.im * algebraMap F L x.imJ, w.im * algebraMap F L x.imK⟩ := by
      intro d' hd z w; ext <;> simp [hd] <;> ring
    exact key _ (by simp [quatImSq]) z w
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp [add_mul]
  commutes' r := by ext <;> simp

/-- `globalTwistedNorm` on the image of `torusEmb` equals `torusEmb` of the `n`-fold `quadGal`
product. -/
theorem torusEmb_globalTwistedNorm {F L : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] (D : QuatAlg F) (σ : L ≃ₐ[F] L)
    (γ : D.Carrier) (n : ℕ)
    (z : (QuadraticAlgebra L (algebraMap F L (quatImSq γ)) 0)ˣ) :
    globalTwistedNorm D σ n (Units.map (torusEmb D L γ).toMonoidHom z) =
      Units.map (torusEmb D L γ).toMonoidHom
        (∏ i ∈ Finset.range n, Units.map (quadGal (quatImSq γ) σ ^ i).toMonoidHom z) := by
  have hcomm (w : (QuadraticAlgebra L (algebraMap F L (quatImSq γ)) 0)ˣ) :
      galoisCarrier D σ (Units.map (torusEmb D L γ).toMonoidHom w) =
        Units.map (torusEmb D L γ).toMonoidHom (Units.map (quadGal (quatImSq γ) σ).toMonoidHom w) := by
    ext <;> simp [galoisCarrier, torusEmb, quadGal]
  induction n with
  | zero => simp [globalTwistedNorm]
  | succ n ih =>
    have h0 : Units.map (quadGal (quatImSq γ) σ ^ 0).toMonoidHom z = z := Units.ext rfl
    have hstep (i : ℕ) : Units.map (quadGal (quatImSq γ) σ).toMonoidHom
        (Units.map (quadGal (quatImSq γ) σ ^ i).toMonoidHom z) =
        Units.map (quadGal (quatImSq γ) σ ^ (i + 1)).toMonoidHom z := Units.ext <| by
      change (quadGal (quatImSq γ) σ) ((quadGal (quatImSq γ) σ ^ i) z.val) = (quadGal (quatImSq γ) σ ^ (i + 1)) z.val
      rw [pow_succ', AlgEquiv.mul_apply]
    rw [globalTwistedNorm, ih, hcomm, ← map_mul, Finset.prod_range_succ', h0, mul_comm, map_prod]
    congr 2; exact Finset.prod_congr rfl fun i _ ↦ hstep i

section CMHelpers

@[instance_reducible]
private def quadEMAlg {F L : Type*} [Field F] [Field L] [Algebra F L] (d : F) :
    Algebra (QuadraticAlgebra F d 0) (QuadraticAlgebra L (algebraMap F L d) 0) :=
  RingHom.toAlgebra
    { toFun := fun z ↦ ⟨algebraMap F L z.re, algebraMap F L z.im⟩
      map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
      map_mul' := fun _ _ ↦ by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun _ _ ↦ by ext <;> simp }

private lemma quadGal_pow_apply {F L : Type*} [Field F] [Field L] [Algebra F L]
    (d : F) (σ : L ≃ₐ[F] L) (k : ℕ) (z : QuadraticAlgebra L (algebraMap F L d) 0) :
    (quadGal d σ ^ k) z = ⟨(σ ^ k) z.re, (σ ^ k) z.im⟩ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih]; ext <;> simp only [pow_succ', AlgEquiv.mul_apply] <;> rfl

private lemma isGalois_quadBaseChange {F L : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Field L] [NumberField L] [NumberField.IsTotallyReal L]
    [Algebra F L] {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p) {d : F} (hd : ∀ ψ : F →+* ℝ, ψ d < 0) :
    let _ : Fact (¬ IsSquare d) := ⟨not_isSquare_of_totally_neg hd⟩
    let _ : Fact (¬ IsSquare (algebraMap F L d)) := ⟨not_isSquare_of_totally_neg fun ψ ↦ hd (ψ.comp (algebraMap F L))⟩
    let _ : Algebra (QuadraticAlgebra F d 0) (QuadraticAlgebra L (algebraMap F L d) 0) := quadEMAlg d
    ∃ σ_M : QuadraticAlgebra L (algebraMap F L d) 0 ≃ₐ[QuadraticAlgebra F d 0] QuadraticAlgebra L (algebraMap F L d) 0,
      IsGalois (QuadraticAlgebra F d 0) (QuadraticAlgebra L (algebraMap F L d) 0) ∧
      IsCyclic (QuadraticAlgebra L (algebraMap F L d) 0 ≃ₐ[QuadraticAlgebra F d 0] QuadraticAlgebra L (algebraMap F L d) 0) ∧
      Module.finrank (QuadraticAlgebra F d 0) (QuadraticAlgebra L (algebraMap F L d) 0) = p ∧
      (∀ z, σ_M z = quadGal d σ z) ∧
      (∀ g : QuadraticAlgebra L (algebraMap F L d) 0 ≃ₐ[QuadraticAlgebra F d 0] QuadraticAlgebra L (algebraMap F L d) 0,
        g ∈ Subgroup.zpowers σ_M) ∧
      (∀ y : QuadraticAlgebra L (algebraMap F L d) 0,
        algebraMap (QuadraticAlgebra F d 0) (QuadraticAlgebra L (algebraMap F L d) 0)
          (Algebra.norm (QuadraticAlgebra F d 0) y) = ∏ i ∈ Finset.range p, (quadGal d σ ^ i) y) := by
  let _ : Fact (¬ IsSquare d) := ⟨not_isSquare_of_totally_neg hd⟩
  let _ : Fact (¬ IsSquare (algebraMap F L d)) := ⟨not_isSquare_of_totally_neg fun ψ ↦ hd (ψ.comp (algebraMap F L))⟩
  let _ : Algebra (QuadraticAlgebra F d 0) (QuadraticAlgebra L (algebraMap F L d) 0) := quadEMAlg d
  let E := QuadraticAlgebra F d 0; let M := QuadraticAlgebra L (algebraMap F L d) 0
  have : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq fun _ ↦ QuadraticAlgebra.ext rfl (map_zero _).symm
  let ιL : L →ₐ[F] M := IsScalarTower.toAlgHom F L M; let ιE : E →ₐ[F] M := IsScalarTower.toAlgHom F E M
  let eL : L ≃ₐ[F] ιL.fieldRange := AlgEquiv.ofInjectiveField ιL; let eE : E ≃ₐ[F] ιE.fieldRange := AlgEquiv.ofInjectiveField ιE
  have : IsGalois F ιL.fieldRange := IsGalois.of_algEquiv eL
  have : FiniteDimensional F ιL.fieldRange := eL.toLinearEquiv.finiteDimensional
  have h_sup : ιL.fieldRange ⊔ ιE.fieldRange = ⊤ := by
    rw [eq_top_iff]; intro z _
    have hω : (QuadraticAlgebra.omega : M) ∈ ιL.fieldRange ⊔ ιE.fieldRange :=
      le_sup_right (a := ιL.fieldRange) (b := ιE.fieldRange) ⟨QuadraticAlgebra.omega, QuadraticAlgebra.ext (map_zero _) (map_one _)⟩
    have hz_eq : ιL z.re + ιL z.im * QuadraticAlgebra.omega = z := QuadraticAlgebra.ext
      (by change z.re + (z.im * 0 + algebraMap F L d * 0 * 1) = z.re; ring)
      (by change 0 + (z.im * 1 + 0 * 0 + 0 * 0 * 1) = z.im; ring)
    rw [← hz_eq]; exact add_mem (le_sup_left (a := ιL.fieldRange) (b := ιE.fieldRange) ⟨z.re, rfl⟩)
      (mul_mem (le_sup_left (a := ιL.fieldRange) (b := ιE.fieldRange) ⟨z.im, rfl⟩) hω)
  have hGal : IsGalois E M := @IsGalois.of_equiv_equiv ιE.fieldRange M _ _ _ E M _ _ _
    (IsGalois.sup_right ιL.fieldRange ιE.fieldRange h_sup) eE.symm.toRingEquiv (RingEquiv.refl M)
    (RingHom.ext fun x ↦ congrArg Subtype.val (eE.apply_symm_apply x))
  have hrank : Module.finrank E M = p := by
    have h1 := Module.finrank_mul_finrank F L M; have h2 := Module.finrank_mul_finrank F E M
    rw [hdeg, QuadraticAlgebra.finrank_eq_two (algebraMap F L d) 0] at h1; rw [QuadraticAlgebra.finrank_eq_two d 0, ← h1] at h2; omega
  let σ_M : M ≃ₐ[E] M := { (quadGal d σ).toRingEquiv with
    commutes' := fun e ↦ by
      change quadGal d σ ⟨algebraMap F L e.re, algebraMap F L e.im⟩ = ⟨algebraMap F L e.re, algebraMap F L e.im⟩
      ext <;> simp [quadGal, σ.commutes] }
  have hpow_eq (k : ℕ) (w : M) : (σ_M ^ k) w = (quadGal d σ ^ k) w := by
    induction k with | zero => rfl | succ k ih => rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih]; rfl
  have hσM_pow : σ_M ^ p = 1 := by ext z <;> simp [hpow_eq, quadGal_pow_apply, ← hσ_ord]
  have hσM_ne : σ_M ≠ 1 := fun h1 ↦ by
    have hσ1 : σ = 1 := by ext a; simpa [σ_M, quadGal] using congrArg (fun f : M ≃ₐ[E] M ↦ (f (QuadraticAlgebra.C a)).re) h1
    rw [hσ1, orderOf_one] at hσ_ord; exact hp.ne_one hσ_ord.symm
  have hσM_ord : orderOf σ_M = p := (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hσM_pow)).resolve_left
    fun h1 ↦ hσM_ne (orderOf_eq_one_iff.mp h1)
  have : Module.Finite F M := Module.Finite.trans L M
  have : FiniteDimensional E M := Module.Finite.of_restrictScalars_finite F E M
  have hcard : Nat.card (M ≃ₐ[E] M) = p := by rw [IsGalois.card_aut_eq_finrank E M, hrank]
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨σ_M, hGal, isCyclic_of_prime_card hcard, hrank, fun _ ↦ rfl, fun g ↦ ?_, fun y ↦ ?_⟩
  · rw [show Subgroup.zpowers σ_M = ⊤ from Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hσM_ord, hcard])]; trivial
  · rw [Algebra.norm_eq_prod_automorphisms E y]
    have hinj (a b : Fin p) (hab : (a : ℕ) ≤ b) (h : σ_M ^ (a : ℕ) = σ_M ^ (b : ℕ)) : a = b := by
      have hsub : σ_M ^ ((b : ℕ) - a) = 1 := mul_right_cancel (b := σ_M ^ (a : ℕ)) (by rw [← pow_add, Nat.sub_add_cancel hab, one_mul, h])
      exact Fin.ext (by have h0 := Nat.eq_zero_of_dvd_of_lt (hσM_ord ▸ orderOf_dvd_of_pow_eq_one hsub) (lt_of_le_of_lt (Nat.sub_le _ _) b.isLt); omega)
    have hbij : Function.Bijective (fun i : Fin p ↦ σ_M ^ (i : ℕ)) := (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij ↦ (le_total (i : ℕ) j).elim (fun h ↦ hinj i j h hij) (fun h ↦ (hinj j i h hij.symm).symm),
        by rw [Fintype.card_fin, Fintype.card_eq_nat_card, hcard]⟩
    rw [← Fintype.prod_bijective _ hbij _ _ (fun _ ↦ rfl), Fin.prod_univ_eq_prod_range (fun i ↦ (σ_M ^ i) y) p]
    exact Finset.prod_congr rfl fun i _ ↦ hpow_eq i y

private lemma continuous_quadGalLoc_prod {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (d : F) (σ : L ≃ₐ[F] L) {w : New.FinPlace L} (hw_fix : New.FinPlace.comap σ.toRingHom w = w) (p : ℕ) :
    Continuous (fun q : New.LocField w × New.LocField w ↦
      let z := ∏ i ∈ Finset.range p, (quadGalLoc d σ hw_fix ^ i) ⟨q.1, q.2⟩; (z.re, z.im)) := by
  have hstep (i : ℕ) : Continuous (fun q : New.LocField w × New.LocField w ↦ ((quadGalLoc d σ hw_fix ^ i) ⟨q.1, q.2⟩).re) ∧
      Continuous (fun q : New.LocField w × New.LocField w ↦ ((quadGalLoc d σ hw_fix ^ i) ⟨q.1, q.2⟩).im) := by
    induction i with
    | zero => simp; exact ⟨continuous_fst, continuous_snd⟩
    | succ i ih => simp only [pow_succ']; exact ⟨(New.continuous_locMap _ hw_fix).comp ih.1, (New.continuous_locMap _ hw_fix).comp ih.2⟩
  have hprod (S : Finset ℕ) : Continuous (fun q : New.LocField w × New.LocField w ↦ (∏ i ∈ S, (quadGalLoc d σ hw_fix ^ i) ⟨q.1, q.2⟩).re) ∧
      Continuous (fun q : New.LocField w × New.LocField w ↦ (∏ i ∈ S, (quadGalLoc d σ hw_fix ^ i) ⟨q.1, q.2⟩).im) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp; exact ⟨continuous_const, continuous_const⟩
    | @insert a s has ih =>
      simp only [Finset.prod_insert has, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
      exact ⟨((hstep a).1.mul ih.1).add ((continuous_const.mul (hstep a).2).mul ih.2),
        (((hstep a).1.mul ih.2).add ((hstep a).2.mul ih.1)).add ((continuous_const.mul (hstep a).2).mul ih.2)⟩
  exact (hprod (Finset.range p)).1.prodMk (hprod (Finset.range p)).2

private lemma quadGalLoc_prod_map {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (d : F) (σ : L ≃ₐ[F] L) {w : New.FinPlace L} (hw_fix : New.FinPlace.comap σ.toRingHom w = w)
    (S : Finset ℕ) (y : QuadraticAlgebra L (algebraMap F L d) 0) :
    ∏ i ∈ S, (quadGalLoc d σ hw_fix ^ i) ⟨algebraMap L (New.LocField w) y.re, algebraMap L (New.LocField w) y.im⟩ =
      ⟨algebraMap L (New.LocField w) (∏ i ∈ S, (quadGal d σ ^ i) y).re,
       algebraMap L (New.LocField w) (∏ i ∈ S, (quadGal d σ ^ i) y).im⟩ := by
  classical
  have h_pt (i : ℕ) : (quadGalLoc d σ hw_fix ^ i) ⟨algebraMap L (New.LocField w) y.re, algebraMap L (New.LocField w) y.im⟩ =
      ⟨algebraMap L (New.LocField w) ((quadGal d σ ^ i) y).re, algebraMap L (New.LocField w) ((quadGal d σ ^ i) y).im⟩ := by
    induction i with | zero => rfl | succ i ih =>
      rw [pow_succ', RingHom.coe_mul, Function.comp_apply, ih]; ext <;> simp [quadGalLoc, quadGal, pow_succ', AlgEquiv.mul_apply, New.locMap_algebraMap]
  rw [Finset.prod_congr rfl fun i _ ↦ h_pt i]
  induction S using Finset.induction_on with
  | empty => ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  | @insert a s has ih => rw [Finset.prod_insert has, ih, Finset.prod_insert has]; ext <;> simp [map_add, map_mul]

end CMHelpers

/-- **Cyclic Hilbert 90 on `L(√d) / F(√d)`**: if `d ∈ F` is totally negative and `z ∈ L(√d)ˣ`
has `∏_{i < p} σ^i(z) = 1`, then `w⁻¹ * z * σ(w) = 1` for some `w ∈ L(√d)ˣ`. -/
theorem exists_div_quadGal_of_prod_eq_one {F L : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Field L] [NumberField L] [NumberField.IsTotallyReal L]
    [Algebra F L] {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    {d : F} (hd : ∀ ψ : F →+* ℝ, ψ d < 0)
    (z : (QuadraticAlgebra L (algebraMap F L d) 0)ˣ)
    (hz : ∏ i ∈ Finset.range p, (quadGal d σ ^ i) z.val = 1) :
    ∃ w : (QuadraticAlgebra L (algebraMap F L d) 0)ˣ,
      w⁻¹ * z * Units.map (quadGal d σ).toMonoidHom w = 1 := by
  let _ : Fact (¬ IsSquare d) := ⟨not_isSquare_of_totally_neg hd⟩
  let _ : Fact (¬ IsSquare (algebraMap F L d)) := ⟨not_isSquare_of_totally_neg fun ψ ↦ hd (ψ.comp (algebraMap F L))⟩
  let _ : Algebra (QuadraticAlgebra F d 0) (QuadraticAlgebra L (algebraMap F L d) 0) := quadEMAlg d
  have : NumberField (QuadraticAlgebra F d 0) := NumberField.of_module_finite F _
  have : NumberField (QuadraticAlgebra L (algebraMap F L d) 0) := NumberField.of_module_finite L _
  obtain ⟨σ_M, _, _, _, hσM_eq, hzpow, hnorm⟩ := isGalois_quadBaseChange hp hdeg σ hσ_ord hd
  have hnorm_z : Algebra.norm (QuadraticAlgebra F d 0) z.val = 1 :=
    (algebraMap (QuadraticAlgebra F d 0) _).injective (by rw [hnorm z.val, hz, map_one])
  obtain ⟨w, hw⟩ := groupCohomology.exists_div_of_norm_eq_one (g := σ_M) hzpow hnorm_z
  refine ⟨w, Units.ext ?_⟩
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, Units.val_one]
  change (w : QuadraticAlgebra L (algebraMap F L d) 0)⁻¹ * z.val * (quadGal d σ) w.val = 1
  rw [← hσM_eq w.val, ← hw]; field_simp [w.ne_zero, (σ_M.map_ne_zero_iff).mpr w.ne_zero]

/-- **Hasse norm theorem on `L(√d) / F(√d)`**: if `d ∈ F` is totally negative, `(r, s) ≠ (0, 0)`,
and at every `σ`-fixed finite place `w` of `L` the element `⟨r, s⟩` is a `p`-fold `σ_loc`-norm in
`L_w[√d]`, then `⟨r, s⟩` is a global `p`-fold `σ`-norm in `L[√d]`. -/
theorem exists_quadGal_prod_eq_of_local {F L : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Field L] [NumberField L] [NumberField.IsTotallyReal L]
    [Algebra F L] {p : ℕ} (hp : p.Prime) [IsGalois F L] (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    {d : F} (hd : ∀ ψ : F →+* ℝ, ψ d < 0) (r s : F) (hrs : r ≠ 0 ∨ s ≠ 0)
    (hloc : ∀ (w : New.FinPlace L) (hw_fix : New.FinPlace.comap σ.toRingHom w = w),
      ∃ z_w : QuadraticAlgebra (New.LocField w)
          (algebraMap L (New.LocField w) (algebraMap F L d)) 0,
        ∏ i ∈ Finset.range p, (quadGalLoc d σ hw_fix ^ i) z_w =
          ⟨algebraMap L (New.LocField w) (algebraMap F L r),
           algebraMap L (New.LocField w) (algebraMap F L s)⟩) :
    ∃ z : (QuadraticAlgebra L (algebraMap F L d) 0)ˣ,
      ∏ i ∈ Finset.range p, (quadGal d σ ^ i) z.val =
        ⟨algebraMap F L r, algebraMap F L s⟩ := by
  let _ : Fact (¬ IsSquare d) := ⟨not_isSquare_of_totally_neg hd⟩
  let _ : Fact (¬ IsSquare (algebraMap F L d)) := ⟨not_isSquare_of_totally_neg fun ψ ↦ hd (ψ.comp (algebraMap F L))⟩
  let _ : Algebra (QuadraticAlgebra F d 0) (QuadraticAlgebra L (algebraMap F L d) 0) := quadEMAlg d
  let E := QuadraticAlgebra F d 0; let M := QuadraticAlgebra L (algebraMap F L d) 0
  have : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq fun _ ↦ QuadraticAlgebra.ext rfl (map_zero _).symm
  have : NumberField E := NumberField.of_module_finite F E; have : NumberField M := NumberField.of_module_finite L M
  obtain ⟨σ_M, _, _, hrank, hσM_eq, _, hnorm⟩ := isGalois_quadBaseChange hp hdeg σ hσ_ord hd
  have : NumberField.IsTotallyComplex E := isTotallyComplex_quadraticAlgebra hd
  let x : Eˣ := Units.mk0 ⟨r, s⟩ fun h0 ↦ hrs.elim (fun h ↦ h (congrArg QuadraticAlgebra.re h0)) (fun h ↦ h (congrArg QuadraticAlgebra.im h0))
  have h_hasse_loc : ∀ v : New.FinPlace E, algebraMap E (New.LocField v) x.val ∈ closure
      (Set.range fun y : M ↦ algebraMap E (New.LocField v) (Algebra.norm E y)) := by
    intro v; obtain ⟨w_M, hw_M⟩ := New.FinPlace.comap_surjective (algebraMap E M) v
    let w : New.FinPlace L := New.FinPlace.below L w_M
    by_cases hw_fix : New.FinPlace.comap σ.toRingHom w = w
    · have hw_u : w.below F = v.below F := by
        ext a
        have hL : RingOfIntegers.mapRingHom (algebraMap L M) (RingOfIntegers.mapRingHom (algebraMap F L) a) =
            RingOfIntegers.mapRingHom (algebraMap F M) a := Subtype.ext (IsScalarTower.algebraMap_apply F L M a.val).symm
        have hE : RingOfIntegers.mapRingHom (algebraMap E M) (RingOfIntegers.mapRingHom (algebraMap F E) a) =
            RingOfIntegers.mapRingHom (algebraMap F M) a := Subtype.ext (IsScalarTower.algebraMap_apply F E M a.val).symm
        simp only [w, ← hw_M, New.FinPlace.below, New.FinPlace.mem_comap, hL, hE]
      rw [mem_closure_iff_nhds]; intro U hU
      let φ_v : New.LocField (v.below F) × New.LocField (v.below F) → New.LocField v := fun q ↦
        New.locMap (algebraMap F E) rfl q.1 + New.locMap (algebraMap F E) rfl q.2 * algebraMap E (New.LocField v) QuadraticAlgebra.omega
      have hφ_apply (e : E) : φ_v (algebraMap F (New.LocField (v.below F)) e.re, algebraMap F (New.LocField (v.below F)) e.im) =
          algebraMap E (New.LocField v) e := by
        dsimp only [φ_v]; simp only [New.locMap_algebraMap]; conv_rhs => rw [← QuadraticAlgebra.re_smul_add_im_smul e]
        simp [Algebra.smul_def]; rfl
      have hV : φ_v ⁻¹' U ∈ nhds (algebraMap F (New.LocField (v.below F)) r, algebraMap F (New.LocField (v.below F)) s) :=
        (by fun_prop : Continuous φ_v).continuousAt.preimage_mem_nhds
          (by simpa [← hφ_apply x.val, show x.val.re = r from rfl, show x.val.im = s from rfl] using hU)
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hV; obtain ⟨V₁, hV₁, V₂, hV₂, hV_sub⟩ := hV
      obtain ⟨γ₁, hγ₁⟩ := Valued.mem_nhds.mp hV₁; obtain ⟨γ₂, hγ₂⟩ := Valued.mem_nhds.mp hV₂
      obtain ⟨e, he_ne, he_pow⟩ := New.exists_v_locMap_eq_pow (algebraMap F L) hw_u
      let δ₁ := MonoidWithZeroHom.ValueGroup₀.embedding γ₁.val; let δ₂ := MonoidWithZeroHom.ValueGroup₀.embedding γ₂.val
      have hδ₁ : (0 : WithZero (Multiplicative ℤ)) < δ₁ ^ e := pow_pos (pos_iff_ne_zero.mpr (by simp [δ₁])) e
      have hδ₂ : (0 : WithZero (Multiplicative ℤ)) < δ₂ ^ e := pow_pos (pos_iff_ne_zero.mpr (by simp [δ₂])) e
      let W : Set (New.LocField w × New.LocField w) :=
        {q | Valued.v (q.1 - algebraMap L (New.LocField w) (algebraMap F L r)) < δ₁ ^ e ∧ Valued.v (q.2 - algebraMap L (New.LocField w) (algebraMap F L s)) < δ₂ ^ e}
      have hW_open : IsOpen W := ((New.isOpen_v_lt w (δ₁ ^ e)).preimage (continuous_fst.sub continuous_const)).inter ((New.isOpen_v_lt w (δ₂ ^ e)).preimage (continuous_snd.sub continuous_const))
      obtain ⟨z_w, hz_w⟩ := hloc w hw_fix
      have hz_mem : (z_w.re, z_w.im) ∈ (fun q : New.LocField w × New.LocField w ↦ let z := ∏ i ∈ Finset.range p, (quadGalLoc d σ hw_fix ^ i) ⟨q.1, q.2⟩; (z.re, z.im)) ⁻¹' W := by
        change Valued.v ((∏ i ∈ Finset.range p, (quadGalLoc d σ hw_fix ^ i) ⟨z_w.re, z_w.im⟩).re - _) < _ ∧ Valued.v ((∏ i ∈ Finset.range p, (quadGalLoc d σ hw_fix ^ i) ⟨z_w.re, z_w.im⟩).im - _) < _
        rw [QuadraticAlgebra.mk_eta, hz_w]; simp [hδ₁, hδ₂]
      obtain ⟨⟨y₁, y₂⟩, hy_mem⟩ := ((HeightOneSpectrum.denseRange_algebraMap L w).prodMap
        (HeightOneSpectrum.denseRange_algebraMap L w)).exists_mem_open (hW_open.preimage (continuous_quadGalLoc_prod d σ hw_fix p)) ⟨(z_w.re, z_w.im), hz_mem⟩
      let y : M := ⟨y₁, y₂⟩; have h_prod_loc := quadGalLoc_prod_map d σ hw_fix (Finset.range p) y; rw [← hnorm y] at h_prod_loc
      change Valued.v ((∏ i ∈ Finset.range p, (quadGalLoc d σ hw_fix ^ i) ⟨algebraMap L _ y₁, algebraMap L _ y₂⟩).re - _) < _ ∧
        Valued.v ((∏ i ∈ Finset.range p, (quadGalLoc d σ hw_fix ^ i) ⟨algebraMap L _ y₁, algebraMap L _ y₂⟩).im - _) < _ at hy_mem
      rw [congrArg QuadraticAlgebra.re h_prod_loc, congrArg QuadraticAlgebra.im h_prod_loc] at hy_mem
      have hcoord (t₁ t₂ : F) (γ : (Valued.v : Valuation (New.LocField (v.below F)) _).ValueGroup₀ˣ)
          (hlt' : Valued.v (algebraMap L (New.LocField w) (algebraMap F L t₁) - algebraMap L (New.LocField w) (algebraMap F L t₂)) < MonoidWithZeroHom.ValueGroup₀.embedding γ.val ^ e) :
          Valued.v.restrict (algebraMap F (New.LocField (v.below F)) t₁ - algebraMap F (New.LocField (v.below F)) t₂) < γ.val := by
        rw [Valuation.restrict_lt_iff_lt_embedding]
        have hlt : Valued.v (New.locMap (algebraMap F L) hw_u (algebraMap F _ t₁ - algebraMap F _ t₂)) < MonoidWithZeroHom.ValueGroup₀.embedding γ.val ^ e := by
          simpa [map_sub, New.locMap_algebraMap] using hlt'
        rw [he_pow] at hlt; exact (pow_lt_pow_iff_left₀ zero_le zero_le he_ne).mp hlt
      exact ⟨algebraMap E (New.LocField v) (Algebra.norm E y), hφ_apply (Algebra.norm E y) ▸ hV_sub ⟨hγ₁ (hcoord _ r γ₁ hy_mem.1), hγ₂ (hcoord _ s γ₂ hy_mem.2)⟩, ⟨y, rfl⟩⟩
    · let stab : Subgroup (M ≃ₐ[E] M) :=
        { carrier := {τ | New.FinPlace.comap (τ : M →+* M) w_M = w_M}, one_mem' := by ext a; rfl
          mul_mem' := fun {a b} ha hb ↦ by
            ext c
            have hcomp : RingOfIntegers.mapRingHom ((a * b : M ≃ₐ[E] M) : M →+* M) c = RingOfIntegers.mapRingHom (a : M →+* M) (RingOfIntegers.mapRingHom (b : M →+* M) c) := Subtype.ext rfl
            simpa [New.FinPlace.mem_comap, hcomp] using (congrArg (fun p : New.FinPlace M ↦ RingOfIntegers.mapRingHom (b : M →+* M) c ∈ p.asIdeal) ha).trans (congrArg (fun p : New.FinPlace M ↦ c ∈ p.asIdeal) hb)
          inv_mem' := fun {a} ha ↦ by
            ext c; have hcomp : RingOfIntegers.mapRingHom (a : M →+* M) (RingOfIntegers.mapRingHom ((a⁻¹ : M ≃ₐ[E] M) : M →+* M) c) = c := Subtype.ext (a.apply_symm_apply c.val)
            have h1 := congrArg (fun p : New.FinPlace M ↦ RingOfIntegers.mapRingHom ((a⁻¹ : M ≃ₐ[E] M) : M →+* M) c ∈ p.asIdeal) ha
            rw [New.FinPlace.mem_comap]; simp only [New.FinPlace.mem_comap, hcomp] at h1; exact (iff_of_eq h1).symm }
      have hne : ∀ g : M ≃ₐ[E] M, g ≠ 1 → New.FinPlace.comap (g : M →+* M) w_M ≠ w_M := fun g hg_ne hg_fix ↦ by
        have htop_g : Subgroup.zpowers g = ⊤ := Subgroup.eq_top_of_card_eq _ <| by
          have hcard : Nat.card (M ≃ₐ[E] M) = p := by rw [IsGalois.card_aut_eq_finrank E M, hrank]
          have hord := (hp.eq_one_or_self_of_dvd _ (hcard ▸ orderOf_dvd_natCard g)).resolve_left fun h1 ↦ hg_ne (orderOf_eq_one_iff.mp h1)
          rw [Nat.card_zpowers, hord, hcard]
        have hσM_fix : σ_M ∈ stab := (Subgroup.zpowers_le.mpr hg_fix) (htop_g.symm ▸ trivial)
        apply hw_fix; ext a; have hre (b : L) : (algebraMap L M b).re = b := rfl; have him (b : L) : (algebraMap L M b).im = 0 := rfl
        have hcomm : (σ_M : M →+* M).comp (algebraMap L M) = (algebraMap L M).comp (σ : L →+* L) := by
          ext b <;> [change (σ_M (algebraMap L M b)).re = _; change (σ_M (algebraMap L M b)).im = _] <;> rw [hσM_eq] <;> simp [quadGal, hre, him]
        have hring : RingOfIntegers.mapRingHom (σ_M : M →+* M) (RingOfIntegers.mapRingHom (algebraMap L M) a) = RingOfIntegers.mapRingHom (algebraMap L M) (RingOfIntegers.mapRingHom (σ : L →+* L) a) := Subtype.ext (RingHom.congr_fun hcomm a.val)
        simpa [w, New.FinPlace.below, New.FinPlace.mem_comap, hring] using congrArg (fun p : New.FinPlace M ↦ RingOfIntegers.mapRingHom (algebraMap L M) a ∈ p.asIdeal) hσM_fix
      subst hw_M
      have h_surj_loc : Function.Surjective (New.locMap (algebraMap E M) rfl) := fun y ↦ by
        have h_norm := New.finAdeleIncl_adeleNorm E M (1 + New.singleAdele w_M (y - 1))
        have h_prod : New.evalAt w_M (∏ g : M ≃ₐ[E] M, New.adeleMap (g : M →+* M) (1 + New.singleAdele w_M (y - 1))) = y := by
          rw [map_prod, Fintype.prod_eq_single 1, show ((1 : M ≃ₐ[E] M) : M →+* M) = RingHom.id M from rfl, New.adeleMap_id]
          · simp
          · intro g hg; change (New.adeleMap (g : M →+* M) (1 + New.singleAdele w_M (y - 1))) w_M = 1
            rw [New.adeleMap_apply (f := (g : M →+* M)) (u := New.FinPlace.comap (g : M →+* M) w_M) (w := w_M) rfl]; simp [New.singleAdele_of_ne (hne g hg)]
        refine ⟨New.adeleNorm E M (1 + New.singleAdele w_M (y - 1)) (w_M.below E), ?_⟩
        simpa [New.finAdeleIncl, New.adeleMap_apply (f := algebraMap E M) rfl] using (congrArg (New.evalAt w_M) h_norm).trans h_prod
      obtain ⟨_, hnorm_loc⟩ := New.IsPlaceOver.finite_and_localNorm_eq_norm E w_M
      let _ : Algebra (New.LocField (w_M.below E)) (New.LocField w_M) := (New.locMap (algebraMap E M) rfl).toAlgebra
      have hrank_loc : Module.finrank (New.LocField (w_M.below E)) (New.LocField w_M) = 1 :=
        (AlgEquiv.ofBijective (Algebra.ofId _ _) ⟨RingHom.injective _, h_surj_loc⟩).toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self _)
      let x_v : (New.LocField (w_M.below E))ˣ := Units.map (algebraMap E (New.LocField (w_M.below E))).toMonoidHom x
      let y_loc : (New.LocField w_M)ˣ := Units.map (algebraMap (New.LocField (w_M.below E)) (New.LocField w_M)).toMonoidHom x_v
      have h_eq : algebraMap E (New.LocField (w_M.below E)) x.val = New.adeleNorm E M (New.locIdele w_M y_loc).val (w_M.below E) := by
        change x_v.val = (New.localNorm E w_M y_loc).val; rw [hnorm_loc y_loc]
        change x_v.val = Algebra.norm (New.LocField (w_M.below E)) (algebraMap (New.LocField (w_M.below E)) (New.LocField w_M) x_v.val)
        rw [Algebra.norm_algebraMap, hrank_loc, pow_one]
      rw [h_eq]; exact New.adeleNorm_mem_closure
  obtain ⟨z, hz⟩ := New.hasse_norm x h_hasse_loc (New.Cohomology.isTotallyPositive_of_isTotallyComplex x.val)
  refine ⟨z, ?_⟩; have h_eq := congrArg (algebraMap E M) (congrArg Units.val hz)
  change algebraMap E M (Algebra.norm E z.val) = algebraMap E M x.val at h_eq
  rw [hnorm z.val] at h_eq; exact h_eq.trans (QuadraticAlgebra.ext rfl rfl)

end Torus

end Lib.HilbertGalois.BaseChange
