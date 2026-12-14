module

public import Lib.General.Geometry.SerreTheorem
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqMat
import Lib.General.Geometry.PointsOfProperSchemes
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Carayol Morita Local-Equation Aux 1: Summand `e₁₁ A[(β-b)^N, u^K]` & Étale Away-From-`u` Vanishing

1. `carayol_morita_pow_direct_summand`: cuts out the finite flat subgroup scheme
   `e₁₁ A[(β - b)^N, u^K]` as an exact retract of `A[p^N]` over any valuation ring `V`.
2. `carayol_morita_etale_away_from_u`: proves `u_J = 0` for any `B`-point killed by `p^N`,
   `(β - b)^N`, `e_u` (`ρ₀_k e_u ≠ 0`), and an absolute Frobenius power over a Noetherian `k`-algebra `B`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Matrix IsLocalRing
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section PowDirectSummand

/-- Finite flat closed-immersion direct summand `e₁₁ A[(β - b)^N, u^K]` of `A[p^N]` over a
valuation ring `V`. -/
theorem carayol_morita_pow_direct_summand {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [NumberField.IsCMField (cmCompositum F d)]
    {u : New.FinPlace F} {K : ℕ} (U : CarayolLocalMatrixUnitsPow 𝒪 u K)
    {p N : ℕ} {b : ℤ}
    (hdvd : (p : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    {e_u e_J : 𝓞 F} (he_sum : e_u + e_J = 1) (heJ : e_J ∈ u.asIdeal ^ K)
    (heu_mul : ∀ a ∈ u.asIdeal ^ K, ((p : 𝓞 F) ^ N) ∣ e_u * a)
    (hpN_mem : ((p : 𝓞 F) ^ N) ∈ u.asIdeal ^ K)
    {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    {A : Over (Spec (CommRingCat.of V))} [New.IsAbelianScheme A]
    [New.ModuleObj (𝓞 (cmCompositum F d)) A]
    (quatAct : 𝒪.carrier → (A ⟶ A))
    (hquat_lin : ∀ q, New.IsLinear (R := 𝓞 (cmCompositum F d)) (quatAct q))
    (hquat_add : ∀ q₁ q₂, quatAct (q₁ + q₂) = quatAct q₁ + quatAct q₂)
    (hquat_mul : ∀ q₁ q₂, quatAct (q₁ * q₂) = quatAct q₂ ≫ quatAct q₁)
    (hquat_int : ∀ a : 𝓞 F, quatAct ⟨algebraMap F D.Carrier (a : F), 𝒪.int_mem a⟩ =
      algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a • 𝟙 A)
    [New.IsIsogeny (((p : 𝓞 (cmCompositum F d)) ^ N) • 𝟙 A)] :
    ∃ (S₁ : Type) (_ : CommRing S₁) (_ : Algebra V S₁) (_ : Module.Finite V S₁)
      (_ : Module.Flat V S₁) (ι₁ : New.specOver V S₁ ⟶ A),
      Mono ι₁ ∧ IsClosedImmersion ι₁.left ∧
      (∀ ⦃T : Over (Spec (CommRingCat.of V))⦄ (y : T ⟶ A),
        (∃ z : T ⟶ New.specOver V S₁, z ≫ ι₁ = y) ↔
        (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) ^ N • y = 0 ∧
        (∀ a ∈ u.asIdeal ^ K, algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a • y = 0) ∧
        y ≫ quatAct U.q₁₁ = y) := by
  let _ := ‹NumberField.IsTotallyReal F›; let E := cmCompositum F d; let β := carayolHalfInt F d
  let c : 𝓞 E := (p : 𝓞 E) ^ N; obtain ⟨r₁, r₂, hr⟩ := (hcop.pow_left (m := N)).pow_right (n := N)
  let f_β : 𝓞 E := r₂ * (star β - (b : 𝓞 E)) ^ N
  have hfβ_kill : c ∣ (β - (b : 𝓞 E)) ^ N * f_β := by
    have hdvdN : c ∣ ((β - (b : 𝓞 E)) * (star β - (b : 𝓞 E))) ^ N := pow_dvd_pow_of_dvd hdvd N
    rw [mul_pow] at hdvdN; refine dvd_trans hdvdN ⟨r₂, ?_⟩; dsimp only [f_β]; ring
  have hfβ_sub : f_β - 1 = -(r₁ * (β - (b : 𝓞 E)) ^ N) := by dsimp only [f_β]; linear_combination hr
  let e_tot : 𝓞 E := f_β * algebraMap (𝓞 F) (𝓞 E) e_u
  have he_tot_β : c ∣ (β - (b : 𝓞 E)) ^ N * e_tot :=
    let ⟨k, hk⟩ := hfβ_kill; ⟨k * algebraMap (𝓞 F) (𝓞 E) e_u, by dsimp only [e_tot]; rw [← mul_assoc, hk, mul_assoc]⟩
  have he_tot_u : ∀ a ∈ u.asIdeal ^ K, c ∣ algebraMap (𝓞 F) (𝓞 E) a * e_tot := fun a ha ↦ by
    obtain ⟨k, hk⟩ := heu_mul a ha; refine ⟨f_β * algebraMap (𝓞 F) (𝓞 E) k, ?_⟩
    have hmap : algebraMap (𝓞 F) (𝓞 E) (e_u * a) = c * algebraMap (𝓞 F) (𝓞 E) k := by rw [hk, map_mul, map_pow, map_natCast]
    calc algebraMap (𝓞 F) (𝓞 E) a * e_tot = f_β * algebraMap (𝓞 F) (𝓞 E) (e_u * a) := by dsimp only [e_tot]; rw [map_mul]; ring
      _ = c * (f_β * algebraMap (𝓞 F) (𝓞 E) k) := by rw [hmap]; ring
  obtain ⟨S, ι, _, hS_flat, _, hι_ker, hι_lift⟩ := New.Variety.exists_finite_kernel_ring (f := c • 𝟙 A) inferInstance
  have _ : Module.Flat V S := hS_flat; have _ : Mono ι := Over.mono_of_mono_left ι
  let P : A ⟶ A := e_tot • quatAct U.q₁₁; have hq11_lin := hquat_lin U.q₁₁
  have hP_smul {T : Over (Spec (CommRingCat.of V))} (y : T ⟶ A) (a : 𝓞 E) : a • (y ≫ P) = (a • y) ≫ P := by
    dsimp only [P]; rw [New.ModuleObj.comp_smul, New.ModuleObj.comp_smul, hq11_lin.smul_comp, smul_comm]
  have hι_c : c • ι = 0 := by rwa [New.ModuleObj.comp_smul, Category.comp_id] at hι_ker
  obtain ⟨p_m, hp_m⟩ := hι_lift (ι ≫ P) (by rw [New.ModuleObj.comp_smul, Category.comp_id, hP_smul, hι_c, AddMonObj.zero_comp])
  obtain ⟨π, hπ⟩ := New.specOver.map_bijective.surjective p_m; subst hπ
  have h_kill_of_c {T : Over (Spec (CommRingCat.of V))} {y : T ⟶ A} (hy : c • y = 0) :
      (β - (b : 𝓞 E)) ^ N • (y ≫ P) = 0 ∧ ∀ a ∈ u.asIdeal ^ K, algebraMap (𝓞 F) (𝓞 E) a • (y ≫ P) = 0 :=
    ⟨let ⟨k, hk⟩ := he_tot_β; by
        rw [show (β - (b : 𝓞 E)) ^ N • (y ≫ P) = ((β - (b : 𝓞 E)) ^ N * e_tot) • (y ≫ quatAct U.q₁₁) from by
          dsimp only [P]; rw [New.ModuleObj.comp_smul, smul_smul], hk, mul_smul, smul_comm c k, ← hq11_lin.smul_comp, hy, AddMonObj.zero_comp, smul_zero],
      fun a ha ↦ let ⟨k, hk⟩ := he_tot_u a ha; by
        rw [show algebraMap (𝓞 F) (𝓞 E) a • (y ≫ P) = (algebraMap (𝓞 F) (𝓞 E) a * e_tot) • (y ≫ quatAct U.q₁₁) from by
          dsimp only [P]; rw [New.ModuleObj.comp_smul, smul_smul], hk, mul_smul, smul_comm c k, ← hq11_lin.smul_comp, hy, AddMonObj.zero_comp, smul_zero]⟩
  have h_etot_fix {T : Over (Spec (CommRingCat.of V))} {y : T ⟶ A}
      (hyβ : (β - (b : 𝓞 E)) ^ N • y = 0) (hyu : ∀ a ∈ u.asIdeal ^ K, algebraMap (𝓞 F) (𝓞 E) a • y = 0) : e_tot • y = y := by
    have h1 : f_β • y = y := by
      rw [← sub_eq_zero, show f_β • y - y = (f_β - 1) • y from by rw [sub_smul, one_smul],
        hfβ_sub, neg_smul, mul_smul, hyβ, smul_zero, neg_zero]
    have h2 : algebraMap (𝓞 F) (𝓞 E) e_u • y = y := by
      rw [← sub_eq_zero, show algebraMap (𝓞 F) (𝓞 E) e_u • y - y =
          (algebraMap (𝓞 F) (𝓞 E) e_u - 1) • y from by rw [sub_smul, one_smul],
        ← map_one (algebraMap (𝓞 F) (𝓞 E)), ← map_sub,
        show e_u - 1 = -e_J by linear_combination he_sum, map_neg, neg_smul, hyu e_J heJ, neg_zero]
    dsimp only [e_tot]; rw [mul_smul, h2, h1]
  have hP_eq {T : Over (Spec (CommRingCat.of V))} {y : T ⟶ A}
      (hyβ : (β - (b : 𝓞 E)) ^ N • y = 0) (hyu : ∀ a ∈ u.asIdeal ^ K, algebraMap (𝓞 F) (𝓞 E) a • y = 0) :
      y ≫ P = y ≫ quatAct U.q₁₁ := by dsimp only [P]; rw [New.ModuleObj.comp_smul, ← hq11_lin.smul_comp, h_etot_fix hyβ hyu]
  have hP_idem {T : Over (Spec (CommRingCat.of V))} {y : T ⟶ A} (hy : c • y = 0) : (y ≫ P) ≫ P = y ≫ P := by
    have hy' : ∀ a ∈ u.asIdeal ^ K, algebraMap (𝓞 F) (𝓞 E) a • (e_tot • y) = 0 := fun a ha ↦ by
      obtain ⟨k, hk⟩ := he_tot_u a ha; rw [smul_smul, hk, mul_smul, smul_comm, hy, smul_zero]
    have hq11 : (e_tot • y) ≫ quatAct U.q₁₁ ≫ quatAct U.q₁₁ = (e_tot • y) ≫ quatAct U.q₁₁ := by
      have hk := comp_quatAct_eq_zero_of_memQuatOrderIdeal_ideal quatAct hquat_lin hquat_add hquat_mul hquat_int hy' U.idem₁₁
      let qa : 𝒪.carrier →+ (A ⟶ A) := AddMonoidHom.mk' quatAct hquat_add
      have hk' : (e_tot • y) ≫ qa (U.q₁₁ * U.q₁₁ - U.q₁₁) = 0 := hk; rw [qa.map_sub, AddGrpObj.comp_sub] at hk'
      have hk'' : (e_tot • y) ≫ quatAct (U.q₁₁ * U.q₁₁) - (e_tot • y) ≫ quatAct U.q₁₁ = 0 := hk'
      rwa [hquat_mul, ← Category.assoc, sub_eq_zero] at hk''
    obtain ⟨hβ, hu⟩ := h_kill_of_c hy
    rw [hP_eq hβ hu, show y ≫ P = (e_tot • y) ≫ quatAct U.q₁₁ from by
      dsimp only [P]; rw [New.ModuleObj.comp_smul, ← hq11_lin.smul_comp], Category.assoc, hq11]
  have hπ_idem : π.comp π = π := New.specOver.map_bijective.injective <| (cancel_mono ι).mp <| by
    rw [← New.specOver.map_comp, Category.assoc, hp_m, ← Category.assoc, hp_m, hP_idem hι_c]
  let I : Ideal S := RingHom.ker π.toRingHom; let S₁ := S ⧸ I
  let q : S →ₐ[V] S₁ := Ideal.Quotient.mkₐ V I; let s : S₁ →ₐ[V] S := Ideal.Quotient.liftₐ I π fun _ h ↦ h
  have hqπ : q.comp π = q := by
    ext y; exact Ideal.Quotient.eq.mpr (by simpa [I, RingHom.mem_ker, map_sub] using congrArg (· - π y) (AlgHom.congr_fun hπ_idem y))
  let ι₁ : New.specOver V S₁ ⟶ A := New.specOver.map q ≫ ι
  have hι₁_closed : IsClosedImmersion ι₁.left := by
    have _ : IsClosedImmersion (New.specOver.map q).left := IsClosedImmersion.spec_of_quotient_mk (R := CommRingCat.of S) I
    change IsClosedImmersion ((New.specOver.map q).left ≫ ι.left); exact IsClosedImmersion.comp _ _
  have hι₁_P : ι₁ ≫ P = ι₁ := by
    rw [show ι₁ ≫ P = New.specOver.map q ≫ ι ≫ P from Category.assoc _ _ _, ← hp_m, ← Category.assoc, New.specOver.map_comp, hqπ]
  refine ⟨S₁, inferInstance, inferInstance, Module.Finite.of_surjective q.toLinearMap Ideal.Quotient.mk_surjective,
    Module.Flat.of_retract s.toLinearMap q.toLinearMap (LinearMap.ext fun x ↦ by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x; exact AlgHom.congr_fun hqπ y),
    ι₁, Over.mono_of_mono_left ι₁, hι₁_closed, fun T y ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨hβ, hu⟩ := h_kill_of_c (by rw [show c • ι₁ = New.specOver.map q ≫ (c • ι) from (New.ModuleObj.comp_smul _ _ _).symm, hι_c, AddMonObj.comp_zero])
    rw [hι₁_P] at hβ hu
    have hzβ : (β - (b : 𝓞 E)) ^ N • (z ≫ ι₁) = 0 := by rw [← New.ModuleObj.comp_smul, hβ, AddMonObj.comp_zero]
    have hzu : ∀ a ∈ u.asIdeal ^ K, algebraMap (𝓞 F) (𝓞 E) a • (z ≫ ι₁) = 0 := fun a ha ↦ by
      rw [← New.ModuleObj.comp_smul, hu a ha, AddMonObj.comp_zero]
    exact ⟨hzβ, hzu, by rw [← hP_eq hzβ hzu, Category.assoc, hι₁_P]⟩
  · rintro ⟨hyβ, hyu, hy_q11⟩
    have hyc : c • y = 0 := by have h := hyu ((p : 𝓞 F) ^ N) hpN_mem; rwa [map_pow, map_natCast] at h
    obtain ⟨w, hw⟩ := hι_lift y (by rw [New.ModuleObj.comp_smul, Category.comp_id]; exact hyc)
    have hw_π : w ≫ New.specOver.map π = w := (cancel_mono ι).mp (by rw [Category.assoc, hp_m, ← Category.assoc, hw, hP_eq hyβ hyu, hy_q11])
    let γ : CommRingCat.of S ⟶ Γ(T.left, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ w.left.appTop
    have hγ_π : CommRingCat.ofHom π.toRingHom ≫ γ = γ := by
      have h_app := congrArg (fun f : T.left ⟶ Spec (CommRingCat.of S) ↦ f.appTop) (congrArg CommaMorphism.left hw_π)
      change (w.left ≫ Spec.map (CommRingCat.ofHom π.toRingHom)).appTop = w.left.appTop at h_app
      rw [Scheme.Hom.comp_appTop] at h_app
      rw [show CommRingCat.ofHom π.toRingHom ≫ γ = (CommRingCat.ofHom π.toRingHom ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).inv) ≫ w.left.appTop from (Category.assoc _ _ _).symm,
        Scheme.ΓSpecIso_inv_naturality, Category.assoc, h_app]
    let γ₁ : CommRingCat.of S₁ ⟶ Γ(T.left, ⊤) := CommRingCat.ofHom <|
      Ideal.Quotient.lift I γ.hom fun x hx ↦ (ConcreteCategory.congr_hom hγ_π x).symm.trans (by
        change γ.hom (π.toRingHom x) = 0; rw [show π.toRingHom x = 0 from hx, map_zero])
    let z_left : T.left ⟶ (New.specOver V S₁).left := T.left.toSpecΓ ≫ Spec.map γ₁
    have hz_fac : z_left ≫ (New.specOver.map q).left = w.left := by
      change T.left.toSpecΓ ≫ Spec.map γ₁ ≫ Spec.map (CommRingCat.ofHom q.toRingHom) = w.left
      rw [← Spec.map_comp, show CommRingCat.ofHom q.toRingHom ≫ γ₁ = γ from by ext x; rfl]
      calc T.left.toSpecΓ ≫ Spec.map γ = (w.left ≫ (Spec (CommRingCat.of S)).toSpecΓ) ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of S)).inv := by
            change _ = (w.left ≫ (New.specOver V S).left.toSpecΓ) ≫ _; rw [Scheme.toSpecΓ_naturality w.left, Category.assoc, ← Spec.map_comp]
        _ = w.left := by rw [Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv]; exact Category.comp_id _
    exact ⟨Over.homMk z_left (by rw [← (New.specOver.map q).w, ← Category.assoc, hz_fac, w.w]),
      Over.OverMorphism.ext (by change z_left ≫ (New.specOver.map q).left ≫ ι.left = y.left; rw [← Category.assoc, hz_fac]; exact congrArg CommaMorphism.left hw)⟩

end PowDirectSummand

section EtaleAwayFromU

private lemma ideal_exists_pow_eq_bot_of_fg_nilpotent {B : Type} [CommRing B]
    {I : Ideal B} (hfg : I.FG) (hnil : ∀ x ∈ I, ∃ n : ℕ, x ^ n = 0) :
    ∃ R : ℕ, I ^ (R + 1) = ⊥ := by
  classical
  obtain ⟨s, rfl⟩ := hfg
  have haux : ∀ t : Finset B, (∀ x ∈ t, ∃ n : ℕ, x ^ n = 0) →
      ∃ R : ℕ, (Ideal.span (t : Set B)) ^ R = ⊥ := by
    intro t
    refine Finset.induction_on t (fun _ ↦ ⟨1, by simp⟩) fun a t hat ih hnil_t ↦ ?_
    obtain ⟨n, hn⟩ := hnil_t a (Finset.mem_insert_self a t)
    obtain ⟨R, hR⟩ := ih fun x hx ↦ hnil_t x (Finset.mem_insert_of_mem hx)
    refine ⟨n + R, ?_⟩
    have hsplit : Ideal.span ((insert a t : Finset B) : Set B) =
        Ideal.span {a} + Ideal.span (t : Set B) := by
      rw [Finset.coe_insert, Ideal.span_insert, Submodule.add_eq_sup]
    have ha_pow : (Ideal.span {a}) ^ n = ⊥ := by
      rw [Ideal.span_singleton_pow, hn, Ideal.span_singleton_zero]
    rw [hsplit, add_pow]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    by_cases hkn : n ≤ k
    · have hk0 : (Ideal.span {a}) ^ k = ⊥ :=
        let ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkn; by rw [hd, pow_add, ha_pow, Ideal.bot_mul]
      change (Ideal.span {a}) ^ k * _ * _ = ⊥; rw [hk0, Ideal.bot_mul, Ideal.bot_mul]
    · have hR0 : (Ideal.span (t : Set B)) ^ (n + R - k) = ⊥ :=
        let ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : R ≤ n + R - k)
        by rw [hd, pow_add, hR, Ideal.bot_mul]
      change _ * (Ideal.span (t : Set B)) ^ (n + R - k) * _ = ⊥; rw [hR0, Ideal.mul_bot, Ideal.bot_mul]
  obtain ⟨R, hR⟩ := haux s fun x hx ↦ hnil x (Ideal.subset_span hx)
  exact ⟨R, by rw [pow_succ, hR, Ideal.bot_mul]⟩

/-- A `C`-point `y` of `A` is infinitesimal along a `k`-algebra map `ψ : C → C'` as soon as its
restriction to `Spec C'` vanishes. -/
private lemma isInfinitesimal_of_specOver_map_comp_eq_zero {k : Type} [Field k]
    {A : Over (Spec (CommRingCat.of k))} [New.IsAbelianScheme A]
    {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] (ψ : C →ₐ[k] C')
    {y : New.specOver k C ⟶ A} (h : New.specOver.map ψ ≫ y = 0) :
    New.IsInfinitesimal (CommRingCat.ofHom ψ.toRingHom) y := by
  -- `Spec ψ`, as a morphism `g` over `Spec k`, is `New.specOver.map ψ` up to the identification
  -- `e` of its source with `New.specOver k C'`
  let T := Over.mk (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ (New.specOver k C).hom)
  let g : T ⟶ New.specOver k C := Over.homMk (Spec.map (CommRingCat.ofHom ψ.toRingHom)) rfl
  have hw : 𝟙 (Spec (CommRingCat.of C')) ≫ (New.specOver k C').hom =
      Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap k C)) := by
    rw [Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f))
      (RingHom.ext fun x ↦ (ψ.commutes x).symm)
  let e : T ⟶ New.specOver k C' := Over.homMk (𝟙 _) hw
  have h_fac : g = e ≫ New.specOver.map ψ := Over.OverMorphism.ext (Category.id_comp _).symm
  have h_zero : g ≫ y = 0 := by rw [h_fac, Category.assoc, h, AddMonObj.comp_zero]
  exact h_zero

/-- The quotient map `B ⧸ I ^ (n + 2) → B ⧸ I ^ (n + 1)` is a square-zero extension. -/
private lemma isSqZeroExt_factor_pow (k : Type) [Field k] {B : Type} [CommRing B] [Algebra k B]
    (I : Ideal B) (n : ℕ) (hle : I ^ (n + 1 + 1) ≤ I ^ (n + 1)) :
    New.IsSqZeroExt (CommRingCat.ofHom (Ideal.Quotient.factorₐ k hle).toRingHom) := by
  refine ⟨Ideal.Quotient.factor_surjective hle, fun {x y} hx hy ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
  have ha : a ∈ I ^ (n + 1) := Ideal.Quotient.eq_zero_iff_mem.mp hx
  have hc : c ∈ I ^ (n + 1) := Ideal.Quotient.eq_zero_iff_mem.mp hy
  change Ideal.Quotient.mk (I ^ (n + 1 + 1)) (a * c) = 0
  refine Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.pow_le_pow_right (by omega : n + 1 + 1 ≤ (n + 1) + (n + 1)) ?_)
  rw [pow_add]; exact Ideal.mul_mem_mul ha hc

/-- Thickening induction. Let `y` be a `B`-point of `A` that vanishes on `Spec (B ⧸ I)`. Suppose
that `y` vanishes on `Spec (B ⧸ I ^ (n + 2))` whenever its restriction there is infinitesimal
along `B ⧸ I ^ (n + 2) → B ⧸ I ^ (n + 1)`. Then `y` vanishes on every `Spec (B ⧸ I ^ (n + 1))`. -/
private lemma specOver_map_mk_pow_comp_eq_zero {k : Type} [Field k]
    {A : Over (Spec (CommRingCat.of k))} [New.IsAbelianScheme A]
    {B : Type} [CommRing B] [Algebra k B] (I : Ideal B) (y : New.specOver k B ⟶ A)
    (hbase : New.specOver.map (Ideal.Quotient.mkₐ k I) ≫ y = 0)
    (hinf : ∀ (n : ℕ) (hle : I ^ (n + 1 + 1) ≤ I ^ (n + 1)),
      New.IsInfinitesimal (CommRingCat.ofHom (Ideal.Quotient.factorₐ k hle).toRingHom)
        (New.specOver.map (Ideal.Quotient.mkₐ k (I ^ (n + 1 + 1))) ≫ y) →
      New.specOver.map (Ideal.Quotient.mkₐ k (I ^ (n + 1 + 1))) ≫ y = 0) (n : ℕ) :
    New.specOver.map (Ideal.Quotient.mkₐ k (I ^ (n + 1))) ≫ y = 0 := by
  induction n with
  | zero =>
    have hle : I ≤ I ^ (0 + 1) := by rw [zero_add, pow_one]
    rw [← Ideal.Quotient.factorₐ_comp_mk k hle, ← New.specOver.map_comp, Category.assoc, hbase,
      AddMonObj.comp_zero]
  | succ n ih =>
    have hle : I ^ (n + 1 + 1) ≤ I ^ (n + 1) := Ideal.pow_le_pow_right (Nat.le_succ (n + 1))
    refine hinf n hle
      (isInfinitesimal_of_specOver_map_comp_eq_zero (Ideal.Quotient.factorₐ k hle) ?_)
    rw [← Category.assoc, New.specOver.map_comp, Ideal.Quotient.factorₐ_comp_mk, ih]

/-- Over a field `k` of char `p` and Noetherian `k`-algebra `B`, any `B`-point of `A` killed by
`p^N`, `(β - b)^N`, `e_u` (with `ρ₀_k e_u ≠ 0`), and an absolute Frobenius power must vanish. -/
theorem carayol_morita_etale_away_from_u {d : ℕ} [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {A : Over (Spec (CommRingCat.of k))} [New.IsAbelianScheme A]
    [New.ModuleObj (𝓞 (cmCompositum F d)) A]
    {V_k : A.left.Opens} {z_k : Fin (carayolAbelianDim F) → Γ(A.left, V_k)}
    {mE_k : 𝓞 (cmCompositum F d) → Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) k}
    (hlie : New.IsLieChart A (𝟙 (Spec (CommRingCat.of k))) V_k z_k mE_k)
    (hmE_add : ∀ a₁ a₂, mE_k (a₁ + a₂) = mE_k a₁ + mE_k a₂)
    (hmE_mul : ∀ a₁ a₂, mE_k (a₁ * a₂) = mE_k a₁ * mE_k a₂) (hmE_one : mE_k 1 = 1)
    {ρ₀_k : 𝓞 (cmCompositum F d) →+* k} {b : ℤ} (hb : ρ₀_k (carayolHalfInt F d - b) = 0)
    {u_k : k} (hu_k : u_k * ρ₀_k (star (carayolHalfInt F d) - carayolHalfInt F d) = 1)
    {P_E_k : Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) k}
    (hP_def : P_E_k = u_k • (mE_k (star (carayolHalfInt F d)) - ρ₀_k (carayolHalfInt F d) • 1))
    (hP_idem : P_E_k * P_E_k = P_E_k)
    (hP_eig : ∀ a : 𝓞 (cmCompositum F d), mE_k a * P_E_k = ρ₀_k a • P_E_k)
    {N : ℕ} (hN : 1 ≤ N) [New.IsIsogeny (((p : 𝓞 (cmCompositum F d)) ^ N) • 𝟙 A)]
    {e_u : 𝓞 F} (heu_ne : ρ₀_k (algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) e_u) ≠ 0)
    {B : Type} [CommRing B] [IsNoetherianRing B] [Algebra k B]
    {m : ℕ} (u_J : New.specOver k B ⟶ A)
    (hu_pN : ((p : 𝓞 (cmCompositum F d)) ^ N) • u_J = 0)
    (hu_βN : (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) ^ N • u_J = 0)
    (hu_eu : algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) e_u • u_J = 0)
    (hu_frob : New.Variety.absFrobenius (k := k) (l := p) m (New.specOver k B) ≫ u_J.left =
      New.Variety.absFrobenius (k := k) (l := p) m (New.specOver k B) ≫ (0 : New.specOver k B ⟶ A).left) :
    u_J = 0 := by
  let _ := ‹NumberField.IsTotallyReal F›
  let E := cmCompositum F d; let β := carayolHalfInt F d
  let mE_hom : 𝓞 E →+* Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) k :=
    { toFun := mE_k, map_one' := hmE_one, map_mul' := hmE_mul,
      map_zero' := by have h := hmE_add 0 0; rw [add_zero] at h; exact left_eq_add.mp h,
      map_add' := hmE_add }
  have hβ_mat : mE_k (β - (b : 𝓞 E)) = ρ₀_k (star β - β) • (1 - P_E_k) := by
    have hρb : ρ₀_k (b : 𝓞 E) = ρ₀_k β := by
      have h0 : ρ₀_k β - ρ₀_k (b : 𝓞 E) = 0 := by simpa [map_sub] using hb
      exact (sub_eq_zero.mp h0).symm
    have hmb : mE_k (b : 𝓞 E) = ρ₀_k β • 1 := by
      change mE_hom (b : 𝓞 E) = _; rw [map_intCast, ← zsmul_one, ← Int.cast_smul_eq_zsmul (R := k)]
      simpa [map_intCast] using congrArg (· • (1 : Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) k)) hρb
    have hβ_star : β = 1 - star β := by rw [carayolHalfInt_star]; abel
    have h1 : mE_k (β - (b : 𝓞 E)) = 1 - mE_k (star β) - ρ₀_k β • 1 := by
      change mE_hom (β - (b : 𝓞 E)) = _
      rw [map_sub]; conv_lhs => rw [hβ_star]
      rw [map_sub, map_one]; exact congrArg (1 - mE_k (star β) - ·) hmb
    have hρ_sum : ρ₀_k (star β - β) + ρ₀_k β + ρ₀_k β = 1 := by
      have h : (star β - β) + β + β = 1 := by rw [carayolHalfInt_star]; abel
      rw [← map_add, ← map_add, h, map_one]
    have hPE_mul : ρ₀_k (star β - β) • P_E_k = mE_k (star β) - ρ₀_k β • 1 := by
      rw [hP_def, smul_smul, mul_comm, hu_k, one_smul]
    rw [h1, smul_sub, hPE_mul]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> [linear_combination -hρ_sum; ring]
  have hβ_pow : mE_k ((β - (b : 𝓞 E)) ^ N) = (ρ₀_k (star β - β)) ^ N • (1 - P_E_k) := by
    have hQ_all : ∀ n : ℕ, (1 - P_E_k) ^ (n + 1) = 1 - P_E_k := fun n ↦
      Nat.rec (by simp) (fun _ ih ↦ by rw [pow_succ, ih, mul_sub, mul_one, sub_mul, one_mul, hP_idem]; abel) n
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    change mE_hom ((β - (b : 𝓞 E)) ^ (n + 1)) = _
    rw [map_pow]; change (mE_k (β - (b : 𝓞 E))) ^ (n + 1) = _; rw [hβ_mat, smul_pow, hQ_all n]
  have hstar_ne : ρ₀_k (star β - β) ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hu_k; exact zero_ne_one hu_k
  have h_inf_zero : ∀ ⦃C C' : CommRingCat⦄ ⦃ψ : C ⟶ C'⦄ [New.IsSqZeroExt ψ]
      ⦃t : Spec C ⟶ Spec (CommRingCat.of k)⦄ ⦃v : Over.mk t ⟶ A⦄,
      New.IsInfinitesimal ψ v → (β - (b : 𝓞 E)) ^ N • v = 0 →
      algebraMap (𝓞 F) (𝓞 E) e_u • v = 0 → v = 0 := by
    intro C C' ψ _ t v hv hvβ hveu
    let φ : CommRingCat.of k ⟶ C := Spec.preimage t
    have ht : Spec.map φ ≫ 𝟙 (Spec (CommRingCat.of k)) = t := by simp [φ]
    have h_in := (hlie.2 ht).1
    have htc0 : New.tangentCoords z_k (0 : Over.mk t ⟶ A) = 0 := by
      have h0 : New.IsInfinitesimal ψ (0 : Over.mk t ⟶ A) := by rw [New.IsInfinitesimal, AddMonObj.comp_zero]
      have h := ((hlie.2 ht).2 h0).2 _ h0; rw [add_zero] at h; exact left_eq_add.mp h
    refine hlie.isEtaleChart.eq_zero_of_tangentCoords_eq_zero h_in hv ?_
    have h1 : ((mE_k ((β - (b : 𝓞 E)) ^ N)).map φ.hom) *ᵥ New.tangentCoords z_k v = 0 := by
      rw [← ((hlie.2 ht).2 hv).1 _, hvβ, htc0]
    have h2 : ((mE_k (algebraMap (𝓞 F) (𝓞 E) e_u)).map φ.hom) *ᵥ New.tangentCoords z_k v = 0 := by
      rw [← ((hlie.2 ht).2 hv).1 _, hveu, htc0]
    have hmap_smul (c : k) (M : Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) k) :
        (c • M).map φ.hom = φ.hom c • M.map φ.hom := by ext i j; simp
    have hmap_sub (M₁ M₂ : Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) k) :
        (M₁ - M₂).map φ.hom = M₁.map φ.hom - M₂.map φ.hom := by ext i j; simp
    have hmap_one : (1 : Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) k).map φ.hom = 1 := by
      ext i j; simp [Matrix.one_apply, apply_ite φ.hom]
    have hmap_mul (M₁ M₂ : Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) k) :
        (M₁ * M₂).map φ.hom = M₁.map φ.hom * M₂.map φ.hom := by ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
    rw [hβ_pow, hmap_smul, hmap_sub, hmap_one, Matrix.smul_mulVec] at h1
    have hunit1 : IsUnit (φ.hom ((ρ₀_k (star β - β)) ^ N)) := (pow_ne_zero N hstar_ne).isUnit.map φ.hom
    have h1' : (1 - P_E_k.map φ.hom) *ᵥ New.tangentCoords z_k v = 0 := by
      have h' := congrArg (hunit1.unit⁻¹.val • ·) h1
      rwa [smul_smul, hunit1.val_inv_mul, one_smul, smul_zero] at h'
    have hPE_fix : P_E_k.map φ.hom *ᵥ New.tangentCoords z_k v = New.tangentCoords z_k v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1'; exact h1'.symm
    have h3 : φ.hom (ρ₀_k (algebraMap (𝓞 F) (𝓞 E) e_u)) • New.tangentCoords z_k v = 0 := by
      calc φ.hom (ρ₀_k (algebraMap (𝓞 F) (𝓞 E) e_u)) • New.tangentCoords z_k v
          = (φ.hom (ρ₀_k (algebraMap (𝓞 F) (𝓞 E) e_u)) • P_E_k.map φ.hom) *ᵥ New.tangentCoords z_k v := by
            rw [Matrix.smul_mulVec, hPE_fix]
        _ = (mE_k (algebraMap (𝓞 F) (𝓞 E) e_u) * P_E_k).map φ.hom *ᵥ New.tangentCoords z_k v := by
            rw [hP_eig, hmap_smul]
        _ = ((mE_k (algebraMap (𝓞 F) (𝓞 E) e_u)).map φ.hom) *ᵥ (P_E_k.map φ.hom *ᵥ New.tangentCoords z_k v) := by
            rw [hmap_mul, Matrix.mulVec_mulVec]
        _ = 0 := by rw [hPE_fix, h2]
    have hunit2 : IsUnit (φ.hom (ρ₀_k (algebraMap (𝓞 F) (𝓞 E) e_u))) := heu_ne.isUnit.map φ.hom
    have h' := congrArg (hunit2.unit⁻¹.val • ·) h3
    rwa [smul_smul, hunit2.val_inv_mul, one_smul, smul_zero] at h'
  obtain ⟨S, ι, _, _, hι_closed, _, hι_lift⟩ :=
    New.Variety.exists_finite_kernel_ring (f := ((p : 𝓞 E) ^ N) • 𝟙 A) inferInstance
  have : IsClosedImmersion ι.left := hι_closed
  obtain ⟨u_S, hu_S⟩ := hι_lift u_J (by rw [New.ModuleObj.comp_smul, Category.comp_id]; exact hu_pN)
  obtain ⟨φ_u, hφ_u⟩ := New.specOver.map_bijective.surjective u_S
  obtain ⟨z_S, hz_S⟩ := hι_lift (0 : New.specOver k B ⟶ A) (by rw [New.ModuleObj.comp_smul, Category.comp_id, smul_zero])
  obtain ⟨φ_0, hφ_0⟩ := New.specOver.map_bijective.surjective z_S
  have hBp : ((p : ℕ) : B) = 0 := New.Variety.natCast_eq_zero_of_over_charP (l := p) (New.specOver k B).hom
  let Fp : B →+* B := New.Variety.frobPow hBp m
  let I : Ideal B := RingHom.ker Fp
  have hbase : New.specOver.map (Ideal.Quotient.mkₐ k I) ≫ u_J = 0 := by
    have hf1 : New.Variety.absFrobenius (k := k) (l := p) m (New.specOver k B) = New.specMap Fp := by
      simpa [Category.id_comp, Category.comp_id, Fp] using
        New.Variety.comp_absFrobenius (k := k) (l := p) m (New.specOver k B) (𝟙 _)
    have h_left : (New.specMap Fp ≫ (New.specOver.map φ_u).left) ≫ ι.left =
        (New.specMap Fp ≫ (New.specOver.map φ_0).left) ≫ ι.left := by
      have h1 : (New.specOver.map φ_u).left ≫ ι.left = u_J.left := by rw [hφ_u]; exact congrArg CommaMorphism.left hu_S
      have h0 : (New.specOver.map φ_0).left ≫ ι.left = (0 : New.specOver k B ⟶ A).left := by rw [hφ_0]; exact congrArg CommaMorphism.left hz_S
      rw [Category.assoc, Category.assoc, h1, h0, ← hf1, hu_frob]
    have h_spec := (cancel_mono ι.left).mp h_left
    have hcomp_eq : Fp.comp φ_u.toRingHom = Fp.comp φ_0.toRingHom := by
      have hpre := congrArg (fun f : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of S) ↦ (Spec.preimage f).hom) h_spec
      simpa [New.specMap, New.specOver.map, Spec.preimage_comp, Spec.preimage_map] using hpre
    have hq_eq : (Ideal.Quotient.mkₐ k I).comp φ_u = (Ideal.Quotient.mkₐ k I).comp φ_0 := by
      ext x; exact Ideal.Quotient.eq.mpr (by
        change Fp (φ_u x - φ_0 x) = 0
        rw [map_sub, sub_eq_zero]; exact RingHom.congr_fun hcomp_eq x)
    calc New.specOver.map (Ideal.Quotient.mkₐ k I) ≫ u_J
        = New.specOver.map (Ideal.Quotient.mkₐ k I) ≫ New.specOver.map φ_u ≫ ι := by rw [hφ_u, hu_S]
      _ = New.specOver.map ((Ideal.Quotient.mkₐ k I).comp φ_u) ≫ ι := by rw [← Category.assoc, New.specOver.map_comp]
      _ = New.specOver.map ((Ideal.Quotient.mkₐ k I).comp φ_0) ≫ ι := by rw [hq_eq]
      _ = New.specOver.map (Ideal.Quotient.mkₐ k I) ≫ (0 : New.specOver k B ⟶ A) := by
          rw [← New.specOver.map_comp, Category.assoc, hφ_0, hz_S]
      _ = 0 := AddMonObj.comp_zero _
  have hstep (n : ℕ) : New.specOver.map (Ideal.Quotient.mkₐ k (I ^ (n + 1))) ≫ u_J = 0 :=
    specOver_map_mk_pow_comp_eq_zero I u_J hbase (fun n hle hv ↦
      have := isSqZeroExt_factor_pow k I n hle
      h_inf_zero hv (by rw [← New.ModuleObj.comp_smul, hu_βN, AddMonObj.comp_zero])
        (by rw [← New.ModuleObj.comp_smul, hu_eu, AddMonObj.comp_zero])) n
  obtain ⟨R, hIR⟩ := ideal_exists_pow_eq_bot_of_fg_nilpotent (IsNoetherian.noetherian I) fun x hx ↦
    ⟨p ^ m, by simpa [I, RingHom.mem_ker, Fp, New.Variety.frobPow_apply] using hx⟩
  let e_bot : B ⧸ I ^ (R + 1) →ₐ[k] B :=
    Ideal.Quotient.liftₐ (I ^ (R + 1)) (AlgHom.id k B) fun x hx ↦ by rw [hIR] at hx; exact hx
  have he_comp : e_bot.comp (Ideal.Quotient.mkₐ k (I ^ (R + 1))) = AlgHom.id k B := by ext x; rfl
  have h_id :
      New.specOver.map e_bot ≫ New.specOver.map (Ideal.Quotient.mkₐ k (I ^ (R + 1))) = 𝟙 _ := by
    rw [New.specOver.map_comp, he_comp]; exact Over.OverMorphism.ext (Spec.map_id _)
  rw [← Category.id_comp u_J, ← h_id, Category.assoc, hstep R, AddMonObj.comp_zero]

end EtaleAwayFromU

end Lib.HilbertGalois.Carayol
