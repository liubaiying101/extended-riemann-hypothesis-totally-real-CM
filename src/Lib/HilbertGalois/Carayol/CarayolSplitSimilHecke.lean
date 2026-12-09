module

public import Lib.HilbertGalois.Carayol.CarayolSimilGroup
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Split-place similitude Hecke elements in `G'(𝔸_f)` (`T_v`, `S_v`, and Iwahori `U_t`)

At a finite place `v = w.below F` split in `D` (`φ : D_v ≃ₐ M₂(F_v)`) and split in `E_d`
(`star w ≠ w`), constructs the finite-adelic element placing `φ⁻¹(diag(a, b))` at `w`,
`φ⁻¹(diag(b⁻¹, a⁻¹))` at `star w`, and `1` elsewhere (`g * g* = 1`, scale `1`).
-/

@[expose] public section

noncomputable section

open NumberField
open scoped Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Local completion inclusion `LocField (w.below F) →+* LocField w`. -/
def carayolLocFieldIncl (d : ℕ) [Fact (d % 4 = 3)] (w : New.FinPlace (cmCompositum F d)) :
    New.LocField (w.below F) →+* New.LocField w :=
  New.locMap (algebraMap F (cmCompositum F d)) rfl

theorem carayolLocFieldIncl_algebraMap (d : ℕ) [Fact (d % 4 = 3)]
    (w : New.FinPlace (cmCompositum F d)) (c : F) :
    carayolLocFieldIncl d w (algebraMap F (New.LocField (w.below F)) c) =
      ((New.evalAt w).comp ((algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d))).comp
        (algebraMap F (cmCompositum F d)))) c := by
  let _ := ‹NumberField.IsTotallyReal F›
  rw [carayolLocFieldIncl, New.locMap_algebraMap]
  rfl

theorem carayolLocalQuatIncl_mul {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    (w : New.FinPlace (cmCompositum F d)) (x y : D.atFinPlace (w.below F)) :
    (⟨carayolLocFieldIncl d w (x * y).re, carayolLocFieldIncl d w (x * y).imI,
      carayolLocFieldIncl d w (x * y).imJ, carayolLocFieldIncl d w (x * y).imK⟩ :
      carayolLocalAlg D (cmCompositum F d) w) =
    (⟨carayolLocFieldIncl d w x.re, carayolLocFieldIncl d w x.imI,
      carayolLocFieldIncl d w x.imJ, carayolLocFieldIncl d w x.imK⟩ :
      carayolLocalAlg D (cmCompositum F d) w) *
    ⟨carayolLocFieldIncl d w y.re, carayolLocFieldIncl d w y.imI,
      carayolLocFieldIncl d w y.imJ, carayolLocFieldIncl d w y.imK⟩ := by
  rcases x with ⟨_, _, _, _⟩; rcases y with ⟨_, _, _, _⟩
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul, map_add, map_sub, map_mul, zero_mul, add_zero,
      carayolLocFieldIncl_algebraMap]

/-- Local quaternion inclusion `D_{w.below F} →+* B_w`. -/
def carayolLocalQuatIncl (D : QuatAlg F) (d : ℕ) [Fact (d % 4 = 3)]
    (w : New.FinPlace (cmCompositum F d)) :
    D.atFinPlace (w.below F) →+* carayolLocalAlg D (cmCompositum F d) w where
  toFun x := ⟨carayolLocFieldIncl d w x.re, carayolLocFieldIncl d w x.imI,
    carayolLocFieldIncl d w x.imJ, carayolLocFieldIncl d w x.imK⟩
  map_one' := QuaternionAlgebra.ext (map_one _) (map_zero _) (map_zero _) (map_zero _)
  map_mul' := carayolLocalQuatIncl_mul w
  map_zero' := QuaternionAlgebra.ext (map_zero _) (map_zero _) (map_zero _) (map_zero _)
  map_add' _ _ := QuaternionAlgebra.ext (map_add _ _ _) (map_add _ _ _) (map_add _ _ _) (map_add _ _ _)

/-- Place `x ∈ B_w` at `w` and `1` at all other places of `E_d`. -/
def carayolSingleAdelic (D : QuatAlg F) (d : ℕ) [Fact (d % 4 = 3)]
    (w : New.FinPlace (cmCompositum F d)) (x : carayolLocalAlg D (cmCompositum F d) w) :
    carayolAdelicAlg D (cmCompositum F d) :=
  ⟨1 + New.singleAdele w (x.re - 1), New.singleAdele w x.imI,
    New.singleAdele w x.imJ, New.singleAdele w x.imK⟩

omit [IsTotallyReal F] in
private lemma carayolEvalAtE_singleAdelic_self {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    (w : New.FinPlace (cmCompositum F d)) (x : carayolLocalAlg D (cmCompositum F d) w) :
    carayolEvalAtE D (cmCompositum F d) w (carayolSingleAdelic D d w x) = x :=
  QuaternionAlgebra.ext (by change (1 + New.singleAdele w (x.re - 1)) w = x.re; simp)
    (by change (New.singleAdele w x.imI) w = x.imI; simp)
    (by change (New.singleAdele w x.imJ) w = x.imJ; simp)
    (by change (New.singleAdele w x.imK) w = x.imK; simp)

omit [IsTotallyReal F] in
private lemma carayolEvalAtE_singleAdelic_ne {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    {v w : New.FinPlace (cmCompositum F d)} (h : v ≠ w)
    (x : carayolLocalAlg D (cmCompositum F d) w) :
    carayolEvalAtE D (cmCompositum F d) v (carayolSingleAdelic D d w x) = 1 :=
  QuaternionAlgebra.ext
    (by change (1 + New.singleAdele w (x.re - 1)) v = 1; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele w x.imI) v = 0; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele w x.imJ) v = 0; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele w x.imK) v = 0; simp [New.singleAdele_of_ne h])

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
private lemma carayolAdelicAlg_ext {D : QuatAlg F} {E : Type} [Field E] [NumberField E]
    [Algebra F E] {x y : carayolAdelicAlg D E}
    (h : ∀ v : New.FinPlace E, carayolEvalAtE D E v x = carayolEvalAtE D E v y) : x = y := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> (ext1 v; first
    | exact congrArg QuaternionAlgebra.re (h v) | exact congrArg QuaternionAlgebra.imI (h v)
    | exact congrArg QuaternionAlgebra.imJ (h v) | exact congrArg QuaternionAlgebra.imK (h v))

theorem carayolSingleAdelic_mul (D : QuatAlg F) (d : ℕ) [Fact (d % 4 = 3)]
    (w : New.FinPlace (cmCompositum F d)) (x y : carayolLocalAlg D (cmCompositum F d) w) :
    carayolSingleAdelic D d w (x * y) =
      carayolSingleAdelic D d w x * carayolSingleAdelic D d w y := by
  let _ := ‹NumberField.IsTotallyReal F›
  refine carayolAdelicAlg_ext fun v ↦ ?_
  by_cases hv : v = w
  · subst hv; rw [map_mul, carayolEvalAtE_singleAdelic_self, carayolEvalAtE_singleAdelic_self,
      carayolEvalAtE_singleAdelic_self]
  · rw [map_mul, carayolEvalAtE_singleAdelic_ne d hv, carayolEvalAtE_singleAdelic_ne d hv,
      carayolEvalAtE_singleAdelic_ne d hv, mul_one]

/-- Local unit embedding `B_wˣ →* B(𝔸_f)ˣ` supported at `w`. -/
def carayolSingleAtE (D : QuatAlg F) (d : ℕ) [Fact (d % 4 = 3)]
    (w : New.FinPlace (cmCompositum F d)) :
    (carayolLocalAlg D (cmCompositum F d) w)ˣ →* carayolAdelicUnits D (cmCompositum F d) :=
  Units.map ⟨⟨carayolSingleAdelic D d w, by ext <;> simp [carayolSingleAdelic]⟩,
    carayolSingleAdelic_mul D d w⟩

private lemma carayolEvalAtE_singleAtE_self {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    (w : New.FinPlace (cmCompositum F d)) (x : (carayolLocalAlg D (cmCompositum F d) w)ˣ) :
    carayolEvalAtE D (cmCompositum F d) w (carayolSingleAtE D d w x).val = x.val :=
  carayolEvalAtE_singleAdelic_self d w x.val

private lemma carayolEvalAtE_singleAtE_ne {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    {v w : New.FinPlace (cmCompositum F d)} (h : v ≠ w)
    (x : (carayolLocalAlg D (cmCompositum F d) w)ˣ) :
    carayolEvalAtE D (cmCompositum F d) v (carayolSingleAtE D d w x).val = 1 :=
  carayolEvalAtE_singleAdelic_ne d h x.val
theorem star_place_below_eq {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w : New.FinPlace (cmCompositum F d)) : (star w).below F = w.below F := by
  ext x
  have h_star : star (RingOfIntegers.mapRingHom (algebraMap F (cmCompositum F d)) x) =
      RingOfIntegers.mapRingHom (algebraMap F (cmCompositum F d)) x :=
    RingOfIntegers.ext <| (New.coe_star_ringOfIntegers _).trans <| by
      simpa using cmCompositum_star_algebraMap F d (x : F)
  simp [New.FinPlace.mem_comap, New.mem_star_place, h_star]

/-- Raw split-place similitude Hecke element in `B(𝔸_f)ˣ`. -/
def carayolSplitHeckeRaw {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : New.FinPlace (cmCompositum F d))
    (φ : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (a b : (New.LocField (w.below F))ˣ) : carayolAdelicUnits D (cmCompositum F d) :=
  carayolSingleAtE D d w (Units.map (carayolLocalQuatIncl D d w).toMonoidHom
      (Units.map φ.symm.toMonoidHom (TauCeti.diagGL ![a, b]))) *
    carayolSingleAtE D d (star w) (Units.map (carayolLocalQuatIncl D d (star w)).toMonoidHom
      (star_place_below_eq w ▸ Units.map φ.symm.toMonoidHom (TauCeti.diagGL ![b⁻¹, a⁻¹])))

omit [IsTotallyReal F] [Algebra F New.Ω] in
private def locFieldCast {u₁ u₂ : New.FinPlace F} (h : u₁ = u₂) : New.LocField u₂ →+* New.LocField u₁ :=
  { toFun x := h ▸ x, map_one' := by subst h; rfl, map_mul' _ _ := by subst h; rfl,
    map_zero' := by subst h; rfl, map_add' _ _ := by subst h; rfl }
omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma continuous_locFieldCast {u₁ u₂ : New.FinPlace F} (h : u₁ = u₂) :
    Continuous (locFieldCast h : New.LocField u₂ → New.LocField u₁) := by subst h; exact continuous_id
omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma locFieldCast_algebraMap {u₁ u₂ : New.FinPlace F} (h : u₁ = u₂) (c : F) :
    locFieldCast h (algebraMap F (New.LocField u₂) c) = algebraMap F (New.LocField u₁) c := by subst h; rfl
omit [IsTotallyReal F] [Algebra F New.Ω] in
private def quatCast {D : QuatAlg F} {u₁ u₂ : New.FinPlace F} (h : u₁ = u₂) : D.atFinPlace u₂ →+* D.atFinPlace u₁ :=
  { toFun x := h ▸ x, map_one' := by subst h; rfl, map_mul' _ _ := by subst h; rfl,
    map_zero' := by subst h; rfl, map_add' _ _ := by subst h; rfl }
omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma val_cast_units {D : QuatAlg F} {u₁ u₂ : New.FinPlace F} (h : u₁ = u₂) (y : (D.atFinPlace u₂)ˣ) :
    ((h ▸ y : (D.atFinPlace u₁)ˣ) : D.atFinPlace u₁) = quatCast h y.val := by subst h; rfl
omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma quatCast_comps {D : QuatAlg F} {u₁ u₂ : New.FinPlace F} (h : u₁ = u₂) (y : D.atFinPlace u₂) :
    (quatCast h y).re = locFieldCast h y.re ∧ (quatCast h y).imI = locFieldCast h y.imI ∧
    (quatCast h y).imJ = locFieldCast h y.imJ ∧ (quatCast h y).imK = locFieldCast h y.imK := by
  subst h; exact ⟨rfl, rfl, rfl, rfl⟩

private lemma conjLoc_carayolLocFieldIncl_star {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : New.FinPlace (cmCompositum F d)) (x : New.LocField (w.below F)) :
    New.conjLoc (star_star w) (carayolLocFieldIncl d (star w) (locFieldCast (star_place_below_eq w) x)) =
      carayolLocFieldIncl d w x := by
  let _ := ‹NumberField F›; let E := cmCompositum F d
  refine (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 F) (K := F) (v := w.below F)).eq
    (fun c : F ↦ ?_) ((New.continuous_locMap _ _).comp ((New.continuous_locMap _ _).comp
      (continuous_locFieldCast _))) (New.continuous_locMap _ _) x
  change New.conjLoc (star_star w) (carayolLocFieldIncl d (star w) (locFieldCast (star_place_below_eq w)
    (algebraMap F (New.LocField (w.below F)) c))) = carayolLocFieldIncl d w (algebraMap F _ c)
  rw [locFieldCast_algebraMap, show carayolLocFieldIncl d (star w) (algebraMap F _ c) =
      algebraMap E (New.LocField (star w)) (algebraMap F E c) from New.locMap_algebraMap _ rfl c,
    show New.conjLoc (star_star w) (algebraMap E (New.LocField (star w)) (algebraMap F E c)) =
      algebraMap E (New.LocField w) (star (algebraMap F E c)) from New.locMap_algebraMap _ _ _,
    show carayolLocFieldIncl d w (algebraMap F _ c) =
      algebraMap E (New.LocField w) (algebraMap F E c) from New.locMap_algebraMap _ rfl c,
    cmCompositum_star_algebraMap]

private lemma conjLoc_carayolLocFieldIncl_self {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : New.FinPlace (cmCompositum F d)) (x : New.LocField (w.below F)) :
    New.conjLoc (rfl : star w = star w) (carayolLocFieldIncl d w x) =
      carayolLocFieldIncl d (star w) (locFieldCast (star_place_below_eq w) x) := by
  let _ := ‹NumberField F›; let E := cmCompositum F d
  refine (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 F) (K := F) (v := w.below F)).eq
    (fun c : F ↦ ?_) ((New.continuous_locMap _ _).comp (New.continuous_locMap _ _))
    ((New.continuous_locMap _ _).comp (continuous_locFieldCast _)) x
  change New.conjLoc (rfl : star w = star w) (carayolLocFieldIncl d w (algebraMap F (New.LocField (w.below F)) c)) =
    carayolLocFieldIncl d (star w) (locFieldCast (star_place_below_eq w) (algebraMap F _ c))
  rw [locFieldCast_algebraMap, show carayolLocFieldIncl d w (algebraMap F _ c) =
      algebraMap E (New.LocField w) (algebraMap F E c) from New.locMap_algebraMap _ rfl c,
    show New.conjLoc (rfl : star w = star w) (algebraMap E (New.LocField w) (algebraMap F E c)) =
      algebraMap E (New.LocField (star w)) (star (algebraMap F E c)) from New.locMap_algebraMap _ _ _,
    show carayolLocFieldIncl d (star w) (algebraMap F _ c) =
      algebraMap E (New.LocField (star w)) (algebraMap F E c) from New.locMap_algebraMap _ rfl c,
    cmCompositum_star_algebraMap]

omit [IsTotallyReal F] in
private def localQuatConjStar {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {u v : New.FinPlace (cmCompositum F d)} (huv : star u = v)
    (x : carayolLocalAlg D (cmCompositum F d) u) : carayolLocalAlg D (cmCompositum F d) v :=
  ⟨New.conjLoc huv x.re, -New.conjLoc huv x.imI, -New.conjLoc huv x.imJ, -New.conjLoc huv x.imK⟩

omit [IsTotallyReal F] in
private lemma carayolEvalAtE_starAdelic {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {u v : New.FinPlace (cmCompositum F d)} (huv : star u = v)
    (z : carayolAdelicAlg D (cmCompositum F d)) :
    carayolEvalAtE D (cmCompositum F d) v (carayolStarAdelic z) =
      localQuatConjStar huv (carayolEvalAtE D (cmCompositum F d) u z) := by
  have hst (a : New.𝔸f (cmCompositum F d)) : (star a) v = New.conjLoc huv (a u) :=
    (New.star_eq_adeleMap a).symm ▸ New.adeleMap_apply (starRingEnd (cmCompositum F d)) (star_eq_iff_star_eq.mp huv) a
  exact QuaternionAlgebra.ext (hst z.re)
    (by change (-star z.imI) v = -New.conjLoc huv (z.imI u); rw [New.finAdele_neg_apply, hst])
    (by change (-star z.imJ) v = -New.conjLoc huv (z.imJ u); rw [New.finAdele_neg_apply, hst])
    (by change (-star z.imK) v = -New.conjLoc huv (z.imK u); rw [New.finAdele_neg_apply, hst])

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
private lemma star_phi_symm_diagGL {K : Type*} [Field K] {c₁ c₃ : K}
    (φ : ℍ[K, c₁, 0, c₃] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) (a b : Kˣ) :
    star (φ.symm (TauCeti.diagGL ![a, b]).val) = φ.symm (TauCeti.diagGL ![b, a]).val := by
  set q := φ.symm (TauCeti.diagGL ![a, b]).val; set q' := φ.symm (TauCeti.diagGL ![b, a]).val
  rcases eq_or_ne a b with rfl | hab
  · have hdiag : (TauCeti.diagGL ![a, a]).val = algebraMap K (Matrix (Fin 2) (Fin 2) K) a.1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal]
    have hq : q = ⟨a.1, 0, 0, 0⟩ := by change φ.symm (TauCeti.diagGL ![a, a]).val = _; rw [hdiag, φ.symm.commutes]; rfl
    change star q = q; rw [hq]; ext <;> simp
  · have hq_not : ∀ c : K, q ≠ algebraMap K ℍ[K, c₁, 0, c₃] c := fun c hc ↦ hab <| Units.ext <| by
      have h := congrArg φ hc; rw [φ.apply_symm_apply, φ.commutes] at h
      have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 0) h
      have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 1 1) h
      simp [Matrix.algebraMap_eq_diagonal] at h0 h1; exact h0.trans h1.symm
    have hadd : q + q' = algebraMap K _ (a.1 + b.1) := by
      have hm : (TauCeti.diagGL ![a, b]).val + (TauCeti.diagGL ![b, a]).val =
          algebraMap K (Matrix (Fin 2) (Fin 2) K) (a.1 + b.1) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal, add_comm]
      simpa [q, q', ← map_add, φ.symm.commutes] using congrArg φ.symm hm
    have hmul : q * q' = algebraMap K _ (a.1 * b.1) := by
      have hm : (TauCeti.diagGL ![a, b]).val * (TauCeti.diagGL ![b, a]).val =
          algebraMap K (Matrix (Fin 2) (Fin 2) K) (a.1 * b.1) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal, mul_comm]
      simpa [q, q', ← map_mul, φ.symm.commutes] using congrArg φ.symm hm
    have hq_poly : q * q - algebraMap K _ (a.1 + b.1) * q + algebraMap K _ (a.1 * b.1) = 0 := by
      rw [← hmul, eq_sub_of_add_eq' hadd, mul_sub, Algebra.commutes]; noncomm_ring
    set t : K := 2 * q.re; set n : K := (q * star q).re
    have hstar_add : q + star q = algebraMap K _ t := by
      rcases q with ⟨_, _, _, _⟩; ext <;> simp [t, Algebra.algebraMap_eq_smul_one]; ring
    have hstar_mul : q * star q = algebraMap K _ n := by
      rcases q with ⟨_, _, _, _⟩; ext <;> simp [n, Algebra.algebraMap_eq_smul_one] <;> ring
    have hq_poly2 : q * q - algebraMap K _ t * q + algebraMap K _ n = 0 := by
      rw [← hstar_mul, eq_sub_of_add_eq' hstar_add, mul_sub, Algebra.commutes]; noncomm_ring
    have hlin : algebraMap K _ (t - (a.1 + b.1)) * q = algebraMap K _ (n - a.1 * b.1) := by
      have hsub : (q * q - algebraMap K _ (a.1 + b.1) * q + algebraMap K _ (a.1 * b.1)) -
          (q * q - algebraMap K _ t * q + algebraMap K _ n) = 0 := by rw [hq_poly, hq_poly2, sub_self]
      rw [map_sub, sub_mul, map_sub]; apply eq_of_sub_eq_zero; rw [← hsub]; noncomm_ring
    have ht : t = a.1 + b.1 := by
      by_contra hne
      have hinv := congrArg (fun z ↦ algebraMap K ℍ[K, c₁, 0, c₃] (t - (a.1 + b.1))⁻¹ * z) hlin
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), map_one, one_mul, ← map_mul] at hinv
      exact hq_not _ hinv
    rw [eq_sub_of_add_eq' hstar_add, ht, eq_sub_of_add_eq' hadd]

theorem carayolSplitHeckeRaw_mul_star {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (φ : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (a b : (New.LocField (w.below F))ˣ) :
    (carayolSplitHeckeRaw w φ a b).val * carayolStarAdelic (carayolSplitHeckeRaw w φ a b).val = 1 := by
  let _ := ‹NumberField F›; let E := cmCompositum F d
  let x₁ : D.atFinPlace (w.below F) := φ.symm (TauCeti.diagGL ![a, b]).val
  let x₂ : D.atFinPlace (w.below F) := φ.symm (TauCeti.diagGL ![b⁻¹, a⁻¹]).val
  have hev_w : carayolEvalAtE D E w (carayolSplitHeckeRaw w φ a b).val = carayolLocalQuatIncl D d w x₁ := by
    rw [carayolSplitHeckeRaw, Units.val_mul, map_mul, carayolEvalAtE_singleAtE_self,
      carayolEvalAtE_singleAtE_ne d hstar.symm, mul_one]; rfl
  have hev_star : carayolEvalAtE D E (star w) (carayolSplitHeckeRaw w φ a b).val =
      carayolLocalQuatIncl D d (star w) (quatCast (star_place_below_eq w) x₂) := by
    rw [carayolSplitHeckeRaw, Units.val_mul, map_mul, carayolEvalAtE_singleAtE_ne d hstar,
      carayolEvalAtE_singleAtE_self, one_mul]
    show carayolLocalQuatIncl D d (star w)
      ((star_place_below_eq w ▸ Units.map φ.symm.toMonoidHom (TauCeti.diagGL ![b⁻¹, a⁻¹])).val) = _
    rw [val_cast_units]; rfl
  have hev_ne {v : New.FinPlace E} (hvw : v ≠ w) (hvsw : v ≠ star w) :
      carayolEvalAtE D E v (carayolSplitHeckeRaw w φ a b).val = 1 := by
    rw [carayolSplitHeckeRaw, Units.val_mul, map_mul, carayolEvalAtE_singleAtE_ne d hvw,
      carayolEvalAtE_singleAtE_ne d hvsw, mul_one]
  refine carayolAdelicAlg_ext fun v ↦ ?_; rw [map_mul, map_one]
  by_cases hvw : v = w
  · rcases hvw with rfl; rw [carayolEvalAtE_starAdelic (star_star v), hev_w, hev_star]
    have ⟨hre, hi, hj, hk⟩ := quatCast_comps (star_place_below_eq v) x₂
    have hconj : localQuatConjStar (star_star v) (carayolLocalQuatIncl D d (star v) (quatCast (star_place_below_eq v) x₂)) =
        carayolLocalQuatIncl D d v (star x₂) := QuaternionAlgebra.ext
      (by change New.conjLoc _ (carayolLocFieldIncl d (star v) _) = carayolLocFieldIncl d v _; rw [hre, conjLoc_carayolLocFieldIncl_star]; simp)
      (by change -New.conjLoc _ (carayolLocFieldIncl d (star v) _) = carayolLocFieldIncl d v _; rw [hi, conjLoc_carayolLocFieldIncl_star, ← map_neg]; simp)
      (by change -New.conjLoc _ (carayolLocFieldIncl d (star v) _) = carayolLocFieldIncl d v _; rw [hj, conjLoc_carayolLocFieldIncl_star, ← map_neg]; simp)
      (by change -New.conjLoc _ (carayolLocFieldIncl d (star v) _) = carayolLocFieldIncl d v _; rw [hk, conjLoc_carayolLocFieldIncl_star, ← map_neg]; simp)
    have hx12 : x₁ * star x₂ = 1 := by
      dsimp [x₁, x₂]; rw [star_phi_symm_diagGL, ← map_mul, ← Units.val_mul, ← map_mul,
        show ![a, b] * ![a⁻¹, b⁻¹] = 1 from by ext i; fin_cases i <;> simp, map_one, Units.val_one, map_one]
    rw [hconj, ← map_mul, hx12, map_one]
  · by_cases hvsw : v = star w
    · rcases hvsw with rfl; rw [carayolEvalAtE_starAdelic (rfl : star w = star w), hev_w, hev_star]
      have ⟨hre, hi, hj, hk⟩ := quatCast_comps (star_place_below_eq w) (star x₁)
      have hconj : localQuatConjStar (rfl : star w = star w) (carayolLocalQuatIncl D d w x₁) =
          carayolLocalQuatIncl D d (star w) (quatCast (star_place_below_eq w) (star x₁)) := QuaternionAlgebra.ext
        (by change New.conjLoc _ (carayolLocFieldIncl d w _) = carayolLocFieldIncl d (star w) _; rw [hre, conjLoc_carayolLocFieldIncl_self]; simp)
        (by change -New.conjLoc _ (carayolLocFieldIncl d w _) = carayolLocFieldIncl d (star w) _; rw [hi, conjLoc_carayolLocFieldIncl_self]; simp [← map_neg])
        (by change -New.conjLoc _ (carayolLocFieldIncl d w _) = carayolLocFieldIncl d (star w) _; rw [hj, conjLoc_carayolLocFieldIncl_self]; simp [← map_neg])
        (by change -New.conjLoc _ (carayolLocFieldIncl d w _) = carayolLocFieldIncl d (star w) _; rw [hk, conjLoc_carayolLocFieldIncl_self]; simp [← map_neg])
      have hx21 : x₂ * star x₁ = 1 := by
        dsimp [x₁, x₂]; rw [star_phi_symm_diagGL, ← map_mul, ← Units.val_mul, ← map_mul,
          show ![b⁻¹, a⁻¹] * ![b, a] = 1 from by ext i; fin_cases i <;> simp, map_one, Units.val_one, map_one]
      rw [hconj, ← map_mul, ← map_mul, hx21, map_one, map_one]
    · have hsvw : star v ≠ w := fun h ↦ hvsw (by rw [← h, star_star])
      have hsvsw : star v ≠ star w := fun h ↦ hvw (star_injective h)
      have h1 : localQuatConjStar (star_star v) (1 : carayolLocalAlg D E (star v)) = 1 :=
        QuaternionAlgebra.ext (by simp [localQuatConjStar]) (by simp [localQuatConjStar])
          (by simp [localQuatConjStar]) (by simp [localQuatConjStar])
      rw [carayolEvalAtE_starAdelic (star_star v), hev_ne hvw hvsw, hev_ne hsvw hsvsw, h1, mul_one]

theorem carayolSplitHeckeRaw_mem_simil {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (φ : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (a b : (New.LocField (w.below F))ˣ) :
    carayolSplitHeckeRaw w φ a b ∈ carayolSimilAdelic D d :=
  ⟨1, 1, one_pos, by simpa using carayolSplitHeckeRaw_mul_star w hstar φ a b⟩

/-- Concrete split-place similitude Hecke element in `G'(𝔸_f)` with scale `1`. -/
def carayolSplitHeckeElem {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (φ : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (a b : (New.LocField (w.below F))ˣ) : carayolSimilAdelic D d :=
  ⟨carayolSplitHeckeRaw w φ a b, carayolSplitHeckeRaw_mem_simil w hstar φ a b⟩

/-- The `T_v` split-similitude element (`diag(1, ϖ)` at `w`, `diag(ϖ⁻¹, 1)` at `star w`). -/
def carayolSplitHeckeT {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (φ : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))) : carayolSimilAdelic D d :=
  carayolSplitHeckeElem w hstar φ 1 (New.uniformizer (w.below F))

/-- The auxiliary Iwahori element `U_t` (`diag(ϖ, ϖ⁻¹)`) lies in `D¹(𝔸_F^f) ⊂ G'(𝔸_f)`. -/
theorem carayolSplitIwahoriU_eq_quatIncl {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (φ : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hsplit_only : ∀ w' : New.FinPlace (cmCompositum F d),
      w'.below F = w.below F → w' = w ∨ w' = star w) :
    (carayolSplitHeckeElem w hstar φ (New.uniformizer (w.below F))
      (New.uniformizer (w.below F))⁻¹).val =
      carayolQuatInclAdelic D (cmCompositum F d)
        (D.diagAtPlace (w.below F) φ (New.uniformizer (w.below F))
          (New.uniformizer (w.below F))⁻¹) := by
  let _ := ‹NumberField F›; let E := cmCompositum F d; let ϖ := New.uniformizer (w.below F)
  let g₀ : D.QuatAdelic := D.singleQuatUnit (w.below F) (Units.map φ.symm.toMonoidHom (TauCeti.diagGL ![ϖ, ϖ⁻¹]))
  have h_incl (w' : New.FinPlace E) (g : D.QuatAdelic) :
      carayolEvalAtE D E w' (carayolQuatInclAdelic D E g).val = carayolLocalQuatIncl D d w' (D.evalAt (w'.below F) g).val :=
    QuaternionAlgebra.ext (New.adeleMap_apply (algebraMap F E) rfl _) (New.adeleMap_apply (algebraMap F E) rfl _)
      (New.adeleMap_apply (algebraMap F E) rfl _) (New.adeleMap_apply (algebraMap F E) rfl _)
  have h_self (u : New.FinPlace F) (x : (D.atFinPlace u)ˣ) : (D.evalAt u (D.singleQuatUnit u x)).val = x.val :=
    QuaternionAlgebra.ext (by change (1 + New.singleAdele u (x.val.re - 1)) u = x.val.re; simp)
      (by change (New.singleAdele u x.val.imI) u = x.val.imI; simp)
      (by change (New.singleAdele u x.val.imJ) u = x.val.imJ; simp) (by change (New.singleAdele u x.val.imK) u = x.val.imK; simp)
  have h_ne {u v : New.FinPlace F} (h : v ≠ u) (x : (D.atFinPlace u)ˣ) : (D.evalAt v (D.singleQuatUnit u x)).val = 1 :=
    QuaternionAlgebra.ext (by change (1 + New.singleAdele u (x.val.re - 1)) v = 1; simp [New.singleAdele_of_ne h])
      (by change (New.singleAdele u x.val.imI) v = 0; simp [New.singleAdele_of_ne h])
      (by change (New.singleAdele u x.val.imJ) v = 0; simp [New.singleAdele_of_ne h])
      (by change (New.singleAdele u x.val.imK) v = 0; simp [New.singleAdele_of_ne h])
  refine Units.ext (carayolAdelicAlg_ext fun w' ↦ ?_)
  change carayolEvalAtE D E w' (carayolSplitHeckeRaw w φ ϖ ϖ⁻¹).val = carayolEvalAtE D E w' (carayolQuatInclAdelic D E g₀).val
  rw [h_incl]
  by_cases hw' : w'.below F = w.below F
  · rcases hsplit_only w' hw' with rfl | rfl
    · rw [carayolSplitHeckeRaw, Units.val_mul, map_mul, carayolEvalAtE_singleAtE_self,
        carayolEvalAtE_singleAtE_ne d hstar.symm, mul_one, h_self]; rfl
    · rw [carayolSplitHeckeRaw, Units.val_mul, map_mul, carayolEvalAtE_singleAtE_ne d hstar,
        carayolEvalAtE_singleAtE_self, one_mul]
      have aux {u₁ u₂ : New.FinPlace F} (h' : u₁ = u₂) : (D.evalAt u₁ g₀).val = quatCast h' (D.evalAt u₂ g₀).val := by subst h'; rfl
      rw [aux (star_place_below_eq w), h_self]
      show carayolLocalQuatIncl D d (star w)
        ((star_place_below_eq w ▸ Units.map φ.symm.toMonoidHom (TauCeti.diagGL ![ϖ⁻¹⁻¹, ϖ⁻¹])).val) = _
      rw [val_cast_units, inv_inv]
  · have hne1 : w' ≠ w := fun h ↦ hw' (by rw [h])
    have hne2 : w' ≠ star w := fun h ↦ hw' (by rw [h, star_place_below_eq])
    rw [carayolSplitHeckeRaw, Units.val_mul, map_mul, carayolEvalAtE_singleAtE_ne d hne1,
      carayolEvalAtE_singleAtE_ne d hne2, mul_one, h_ne hw', map_one]

end Lib.HilbertGalois.Carayol
