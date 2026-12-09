module

public import Lib.HilbertGalois.Carayol.CarayolPELDatum
public import Lib.HilbertGalois.Carayol.ImaginaryQuadSplit
import Lib.ClassField.Places.ProfiniteGalois
import Lib.HilbertGalois.Carayol.CarayolAdelicLatticeBase
import Lib.HilbertGalois.Carayol.CarayolHermitianOrth
import Lib.PadicComparison.Descent.TestCategory
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Orthogonal `F`-Basis on `V⁺ ⊆ B`

Constructs the `4`-dimensional `F`-subspace `V⁺ = ker(S - id) ⊆ carayolAlg D (cmCompositum F d)`
and an orthogonal `F`-basis `(e₀, e₁, e₂, e₃)` with `x * carayolStar x = q_V(x) • β`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix Submodule
open scoped Quaternion Matrix NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section VPlusAux

theorem carayol_hermitian_vplus_basis {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)]
    {β : (carayolAlg D (cmCompositum F d))ˣ} {u₀ : (cmCompositum F d)ˣ}
    (hu₀ : u₀.val * star u₀.val = quatNrd β.val)
    (hβ : carayolStar β.val = β.val) :
    ∃ (e : Fin 4 → carayolAlg D (cmCompositum F d)) (d_c : Fin 4 → Fˣ),
      LinearIndependent (cmCompositum F d) e ∧
      (∀ (x₀ x₁ x₂ x₃ : F),
        let x : carayolAlg D (cmCompositum F d) :=
          algebraMap F (cmCompositum F d) x₀ • e 0 +
          algebraMap F (cmCompositum F d) x₁ • e 1 +
          algebraMap F (cmCompositum F d) x₂ • e 2 +
          algebraMap F (cmCompositum F d) x₃ • e 3
        x * carayolStar x =
          algebraMap F (cmCompositum F d)
            (d_c 0 * x₀ ^ 2 + d_c 1 * x₁ ^ 2 + d_c 2 * x₂ ^ 2 + d_c 3 * x₃ ^ 2) • β.val) ∧
      (∀ (i j : Fin 4), e i * carayolStar (e j) + e j * carayolStar (e i) =
        (if i = j then 2 * algebraMap F (cmCompositum F d) (d_c i) else 0) • β.val) ∧
      (∀ (i j : Fin 4), (star u₀.val)⁻¹ * quatTrd (e i * star (e j)) / 2 =
        if i = j then algebraMap F (cmCompositum F d) (d_c i) else 0) := by
  classical
  have hd : d ≠ 0 := by have := Fact.out (p := d % 4 = 3); omega
  let σ : carayolAlg D (cmCompositum F d) → carayolAlg D (cmCompositum F d) :=
    fun x ↦ ⟨star x.re, star x.imI, star x.imJ, star x.imK⟩
  have hσ_add (x y : carayolAlg D (cmCompositum F d)) : σ (x + y) = σ x + σ y :=
    QuaternionAlgebra.ext (star_add _ _) (star_add _ _) (star_add _ _) (star_add _ _)
  have hσ_smul (c : cmCompositum F d) (x : carayolAlg D (cmCompositum F d)) :
      σ (c • x) = star c • σ x :=
    QuaternionAlgebra.ext
      (by change star (c * x.re) = star c * star x.re; rw [star_mul, mul_comm])
      (by change star (c * x.imI) = star c * star x.imI; rw [star_mul, mul_comm])
      (by change star (c * x.imJ) = star c * star x.imJ; rw [star_mul, mul_comm])
      (by change star (c * x.imK) = star c * star x.imK; rw [star_mul, mul_comm])
  have hstar_smul (c : cmCompositum F d) (x : carayolAlg D (cmCompositum F d)) :
      star (c • x) = c • star x := by
    rcases x with ⟨_, _, _, _⟩
    exact QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)
  have hnrd_smul (c : cmCompositum F d) (x : carayolAlg D (cmCompositum F d)) :
      quatNrd (c • x) = c ^ 2 * quatNrd x := by
    rcases x with ⟨_, _, _, _⟩; simp [quatNrd]; ring
  have hre_smul (c : cmCompositum F d) :
      ({ re := c, imI := 0, imJ := 0, imK := 0 } : carayolAlg D (cmCompositum F d)) = c • 1 :=
    QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)
  have ha : star (algebraMap F (cmCompositum F d) D.a) = algebraMap F (cmCompositum F d) D.a :=
    cmCompositum_star_algebraMap F d D.a
  have hb : star (algebraMap F (cmCompositum F d) D.b) = algebraMap F (cmCompositum F d) D.b :=
    cmCompositum_star_algebraMap F d D.b
  have hσ_mul (x y : carayolAlg D (cmCompositum F d)) : σ (x * y) = σ x * σ y := by
    rcases x with ⟨_, _, _, _⟩; rcases y with ⟨_, _, _, _⟩
    exact QuaternionAlgebra.ext (by simp [σ, ha, hb]) (by simp [σ, hb])
      (by simp [σ, ha]) (by simp [σ])
  have hσ_invol (x : carayolAlg D (cmCompositum F d)) : σ (σ x) = x :=
    QuaternionAlgebra.ext (star_star _) (star_star _) (star_star _) (star_star _)
  have hcarayolStar_eq (x : carayolAlg D (cmCompositum F d)) : carayolStar x = star (σ x) := by
    rcases x with ⟨_, _, _, _⟩; exact QuaternionAlgebra.ext (by simp [carayolStar, σ])
      (by simp [carayolStar, σ]) (by simp [carayolStar, σ]) (by simp [carayolStar, σ])
  have hσ_β : σ β.val = star β.val := by
    have h := congrArg star hβ; rw [hcarayolStar_eq, star_star] at h; exact h
  have hβ_σβ : β.val * σ β.val = (u₀.val * star u₀.val) • (1 : carayolAlg D (cmCompositum F d)) := by
    rw [hσ_β, quat_mul_star_eq_nrd', hre_smul, hu₀]
  have hσ_nrd (x : carayolAlg D (cmCompositum F d)) : quatNrd (σ x) = star (quatNrd x) := by
    rcases x with ⟨_, _, _, _⟩; simp [σ, quatNrd]; rw [ha, hb]
  let S : carayolAlg D (cmCompositum F d) →ₗ[F] carayolAlg D (cmCompositum F d) :=
    { toFun := fun x ↦ (u₀⁻¹ : (cmCompositum F d)ˣ).val • (β.val * σ x)
      map_add' := fun x y ↦ by rw [hσ_add, mul_add, smul_add]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]
        rw [← algebraMap_smul (cmCompositum F d) c x, hσ_smul, cmCompositum_star_algebraMap,
          mul_smul_comm, smul_smul, mul_comm _ (algebraMap F (cmCompositum F d) c), ← smul_smul]
        exact algebraMap_smul (cmCompositum F d) c _ }
  have hSS (x : carayolAlg D (cmCompositum F d)) : S (S x) = x := by
    dsimp [S]
    rw [hσ_smul, hσ_mul, hσ_invol, mul_smul_comm, smul_smul, ← mul_assoc, hβ_σβ, smul_mul_assoc,
      one_mul, smul_smul, Units.val_inv_eq_inv_val, star_inv₀, mul_comm (u₀.val⁻¹),
      ← _root_.mul_inv_rev, inv_mul_cancel₀ (mul_ne_zero u₀.ne_zero (star_ne_zero.mpr u₀.ne_zero)),
      one_smul]
  have hS_sqrt (x : carayolAlg D (cmCompositum F d)) :
      S (sqrtNegDGen F d • x) = -(sqrtNegDGen F d • S x) := by
    dsimp [S]
    rw [hσ_smul, cmCompositum_star_sqrtNegDGen, neg_smul, mul_neg, smul_neg, mul_smul_comm,
      smul_smul, smul_smul, mul_comm]
  let Vplus : Submodule F (carayolAlg D (cmCompositum F d)) := LinearMap.ker (S - LinearMap.id)
  let Vminus : Submodule F (carayolAlg D (cmCompositum F d)) := LinearMap.ker (S + LinearMap.id)
  have hVplus_mem (x : carayolAlg D (cmCompositum F d)) : x ∈ Vplus ↔ S x = x := by
    simp [Vplus, LinearMap.mem_ker, sub_eq_zero]
  have hVminus_mem (x : carayolAlg D (cmCompositum F d)) : x ∈ Vminus ↔ S x = -x := by
    simp [Vminus, LinearMap.mem_ker, add_eq_zero_iff_eq_neg]
  have hsqrt_ne : sqrtNegDGen F d ≠ 0 := fun h ↦ by
    have h2 := sqrtNegDGen_sq F d
    rw [h, zero_pow two_ne_zero, zero_eq_neg, Nat.cast_eq_zero] at h2; exact hd h2
  let equivPM : Vplus ≃ₗ[F] Vminus :=
    { toFun := fun x ↦ ⟨sqrtNegDGen F d • x.1, (hVminus_mem _).mpr (by rw [hS_sqrt, (hVplus_mem _).mp x.2])⟩
      map_add' := fun x y ↦ Subtype.ext (smul_add _ _ _)
      map_smul' := fun c x ↦ Subtype.ext (by
        simp only [SetLike.val_smul]
        rw [← algebraMap_smul (cmCompositum F d) c x.1, smul_smul, mul_comm, ← smul_smul]
        exact algebraMap_smul (cmCompositum F d) c (sqrtNegDGen F d • x.1))
      invFun := fun y ↦ ⟨(sqrtNegDGen F d)⁻¹ • y.1, (hVplus_mem _).mpr (by
        have hS_inv : S ((sqrtNegDGen F d)⁻¹ • y.1) = -((sqrtNegDGen F d)⁻¹ • S y.1) := by
          have h := hS_sqrt ((sqrtNegDGen F d)⁻¹ • y.1)
          rw [smul_smul, mul_inv_cancel₀ hsqrt_ne, one_smul] at h
          have h' := congrArg ((sqrtNegDGen F d)⁻¹ • ·) h
          rw [smul_neg, smul_smul, inv_mul_cancel₀ hsqrt_ne, one_smul] at h'
          calc S ((sqrtNegDGen F d)⁻¹ • y.1) = -(-S ((sqrtNegDGen F d)⁻¹ • y.1)) := (neg_neg _).symm
            _ = -((sqrtNegDGen F d)⁻¹ • S y.1) := congrArg Neg.neg h'.symm
        rw [hS_inv, (hVminus_mem _).mp y.2, smul_neg, neg_neg])⟩
      left_inv := fun x ↦ Subtype.ext (by simp [smul_smul, hsqrt_ne])
      right_inv := fun y ↦ Subtype.ext (by simp [smul_smul, hsqrt_ne]) }
  have hdisj : Vplus ⊓ Vminus = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨hx1, hx2⟩
    change x ∈ Vplus at hx1; change x ∈ Vminus at hx2
    rw [hVplus_mem] at hx1; rw [hVminus_mem] at hx2
    have h2 : (2 : cmCompositum F d) • x = 0 := by
      rw [two_smul]; conv_lhs => rhs; rw [hx1.symm.trans hx2]
      exact add_neg_cancel x
    have h1 := congrArg ((2 : cmCompositum F d)⁻¹ • ·) h2
    rw [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : cmCompositum F d) ≠ 0), one_smul, smul_zero] at h1
    exact h1
  have hsup : Vplus ⊔ Vminus = ⊤ := by
    rw [eq_top_iff]; intro x _
    have h2inv : (2 : cmCompositum F d)⁻¹ = algebraMap F (cmCompositum F d) (2 : F)⁻¹ := by rw [map_inv₀, map_ofNat]
    have hS_half (z : carayolAlg D (cmCompositum F d)) :
        S ((2 : cmCompositum F d)⁻¹ • z) = (2 : cmCompositum F d)⁻¹ • S z := by
      rw [h2inv, algebraMap_smul (cmCompositum F d), S.map_smul, ← algebraMap_smul (cmCompositum F d)]
    let x1 : carayolAlg D (cmCompositum F d) := (2 : cmCompositum F d)⁻¹ • (x + S x)
    let x2 : carayolAlg D (cmCompositum F d) := (2 : cmCompositum F d)⁻¹ • (x - S x)
    have hx1 : x1 ∈ Vplus := (hVplus_mem _).mpr (by dsimp [x1]; rw [hS_half, map_add, hSS, add_comm])
    have hx2 : x2 ∈ Vminus := (hVminus_mem _).mpr (by dsimp [x2]; rw [hS_half, map_sub, hSS, ← smul_neg, neg_sub])
    rw [show x = x1 + x2 from by dsimp [x1, x2]; rw [← smul_add, add_add_sub_cancel,
      ← two_smul (cmCompositum F d), smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : cmCompositum F d) ≠ 0), one_smul]]
    exact Submodule.mem_sup.mpr ⟨x1, hx1, x2, hx2, rfl⟩
  have hdim_V : Module.finrank F Vplus = 4 := by
    have _ : FiniteDimensional F (carayolAlg D (cmCompositum F d)) :=
      let _ : IsScalarTower F (cmCompositum F d) (carayolAlg D (cmCompositum F d)) := IsScalarTower.of_algebraMap_eq' rfl
      FiniteDimensional.trans F (cmCompositum F d) (carayolAlg D (cmCompositum F d))
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq Vplus Vminus
    rw [hsup, hdisj, finrank_top, finrank_bot, add_zero] at hsum
    have heq := equivPM.finrank_eq
    have hdimB : Module.finrank F (carayolAlg D (cmCompositum F d)) = 8 := by
      have _ : IsScalarTower F (cmCompositum F d) (carayolAlg D (cmCompositum F d)) := IsScalarTower.of_algebraMap_eq' rfl
      rw [← Module.finrank_mul_finrank F (cmCompositum F d) (carayolAlg D (cmCompositum F d)),
        cmCompositum_finrank_eq_two F hd, carayolAlg_finrank_over_E]
    linarith
  let B_E (x y : carayolAlg D (cmCompositum F d)) : cmCompositum F d := (star u₀.val)⁻¹ * quatTrd (x * star y) / 2
  have hBE_star (x y : Vplus) : star (B_E x.1 y.1) = B_E x.1 y.1 := by
    have hv (z : carayolAlg D (cmCompositum F d)) (hz : z ∈ Vplus) :
        star ((star u₀.val)⁻¹ * quatNrd z) = (star u₀.val)⁻¹ * quatNrd z := by
      have hβσ : β.val * σ z = u₀.val • z := by
        simpa [S, smul_smul, u₀.ne_zero] using congrArg (u₀.val • ·) ((hVplus_mem z).mp hz)
      have hn : (u₀.val * star u₀.val) * star (quatNrd z) = u₀.val ^ 2 * quatNrd z := by
        have h := congrArg quatNrd hβσ
        rwa [map_mul, hσ_nrd, ← hu₀, hnrd_smul] at h
      have hn' : star u₀.val * star (quatNrd z) = u₀.val * quatNrd z :=
        mul_left_cancel₀ u₀.ne_zero (by linear_combination hn)
      have h_mul := congrArg ((u₀.val * star u₀.val)⁻¹ * ·) hn'
      simp only [star_mul', star_inv₀, star_star]
      calc u₀.val⁻¹ * star (quatNrd z) = (u₀.val * star u₀.val)⁻¹ * (star u₀.val * star (quatNrd z)) := by
            field_simp [u₀.ne_zero, star_ne_zero.mpr u₀.ne_zero]
        _ = (u₀.val * star u₀.val)⁻¹ * (u₀.val * quatNrd z) := by rw [hn']
        _ = (star u₀.val)⁻¹ * quatNrd z := by field_simp [u₀.ne_zero, star_ne_zero.mpr u₀.ne_zero]
    have htr : B_E x.1 y.1 =
        (((star u₀.val)⁻¹ * quatNrd (x.1 + y.1) - (star u₀.val)⁻¹ * quatNrd x.1 -
          (star u₀.val)⁻¹ * quatNrd y.1)) / 2 := by
      dsimp [B_E]; rw [← quatNrd_add_sub]; ring
    rw [htr, star_div₀, star_ofNat, star_sub, star_sub, hv (x.1 + y.1) (Vplus.add_mem x.2 y.2), hv x.1 x.2, hv y.1 y.2]
  have hBE_eq_F (a b : Vplus) :
      algebraMap F (cmCompositum F d) (cmRealPart d (B_E a.1 b.1)) = B_E a.1 b.1 := by
    have h := (cmPart_spec d (B_E a.1 b.1)).1; rw [hBE_star a b] at h; simpa [two_mul] using h
  let BV : Vplus →ₗ[F] Vplus →ₗ[F] F :=
    { toFun := fun x ↦
        { toFun := fun y ↦ cmRealPart d (B_E x.1 y.1)
          map_add' := fun y₁ y₂ ↦ (algebraMap F (cmCompositum F d)).injective (by
            have hE : B_E x.1 (y₁ + y₂).1 = B_E x.1 y₁.1 + B_E x.1 y₂.1 := by
              change (star u₀.val)⁻¹ * quatTrd (x.1 * star (y₁.1 + y₂.1)) / 2 = _
              rw [star_add, mul_add, map_add]; ring
            rw [map_add, hBE_eq_F, hBE_eq_F, hBE_eq_F, hE])
          map_smul' := fun c y ↦ (algebraMap F (cmCompositum F d)).injective (by
            have hE : B_E x.1 (c • y).1 = algebraMap F (cmCompositum F d) c * B_E x.1 y.1 := by
              change (star u₀.val)⁻¹ * quatTrd (x.1 * star (c • y).1) / 2 = _
              rw [SetLike.val_smul, ← algebraMap_smul (cmCompositum F d) c y.1, hstar_smul,
                mul_smul_comm, map_smul, smul_eq_mul]; ring
            rw [RingHom.id_apply, smul_eq_mul, map_mul, hBE_eq_F, hBE_eq_F, hE]) }
      map_add' := fun x₁ x₂ ↦ by
        ext y; apply (algebraMap F (cmCompositum F d)).injective
        have hE : B_E (x₁ + x₂).1 y.1 = B_E x₁.1 y.1 + B_E x₂.1 y.1 := by
          change (star u₀.val)⁻¹ * quatTrd ((x₁.1 + x₂.1) * star y.1) / 2 = _
          rw [add_mul, map_add]; ring
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        change _ = algebraMap F (cmCompositum F d) (cmRealPart d (B_E x₁.1 y.1) + cmRealPart d (B_E x₂.1 y.1))
        rw [map_add, hBE_eq_F, hBE_eq_F, hBE_eq_F, hE]
      map_smul' := fun c x ↦ by
        ext y; apply (algebraMap F (cmCompositum F d)).injective
        have hE : B_E (c • x).1 y.1 = algebraMap F (cmCompositum F d) c * B_E x.1 y.1 := by
          change (star u₀.val)⁻¹ * quatTrd ((c • x).1 * star y.1) / 2 = _
          rw [SetLike.val_smul, ← algebraMap_smul (cmCompositum F d) c x.1, smul_mul_assoc,
            map_smul, smul_eq_mul]; ring
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        change _ = algebraMap F (cmCompositum F d) (c * cmRealPart d (B_E x.1 y.1))
        rw [map_mul, hBE_eq_F, hBE_eq_F, hE] }
  have hBV_symm (x y : Vplus) : BV x y = BV y x := (algebraMap F (cmCompositum F d)).injective <| by
    have htr : quatTrd (x.1 * star y.1) = quatTrd (y.1 * star x.1) := by
      rcases x.1 with ⟨_, _, _, _⟩; rcases y.1 with ⟨_, _, _, _⟩; simp [quatTrd]; ring
    dsimp [BV]; rw [hBE_eq_F, hBE_eq_F]; dsimp [B_E]; rw [htr]
  have hBV_nondeg (x : Vplus) (hx : x ≠ 0) : ∃ y : Vplus, BV x y ≠ 0 := by
    by_contra h0; push Not at h0
    have hE0 (y : Vplus) : quatTrd (x.1 * star y.1) = 0 := by
      have hs : algebraMap F (cmCompositum F d) (BV x y) = B_E x.1 y.1 := hBE_eq_F x y
      rw [h0 y, map_zero] at hs
      have hmul := congrArg (2 * star u₀.val * ·) hs.symm; rw [mul_zero] at hmul; dsimp [B_E] at hmul
      rwa [show 2 * star u₀.val * ((star u₀.val)⁻¹ * quatTrd (x.1 * star y.1) / 2) =
          quatTrd (x.1 * star y.1) from by field_simp [star_ne_zero.mpr u₀.ne_zero]] at hmul
    have hz0 (z : carayolAlg D (cmCompositum F d)) : quatTrd (x.1 * star z) = 0 := by
      obtain ⟨y1, hy1, y2m, hy2m, rfl⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : z ∈ Vplus ⊔ Vminus)
      obtain ⟨y2, hy2⟩ := equivPM.surjective ⟨y2m, hy2m⟩
      rw [← show (equivPM y2).1 = y2m from congrArg Subtype.val hy2]; dsimp [equivPM]
      rw [star_add, hstar_smul, mul_add, mul_smul_comm, map_add, map_smul, hE0 ⟨y1, hy1⟩, hE0 y2, smul_zero, add_zero]
    have hx0 : x.1 = 0 := by
      rcases hxr : x.1 with ⟨r, i, j, k⟩
      have h1 := hz0 1; have hi := hz0 ⟨0, 1, 0, 0⟩; have hj := hz0 ⟨0, 0, 1, 0⟩; have hk := hz0 ⟨0, 0, 0, 1⟩
      simp [quatTrd, hxr] at h1 hi hj hk
      exact QuaternionAlgebra.ext (by simp [h1]) (by simp [hi.resolve_left D.ha])
        (by simp [hj.resolve_left D.hb]) (by simp [hk.resolve_left (not_or_intro D.ha D.hb)])
    exact hx (Subtype.ext hx0)
  obtain ⟨eV, d_c, hlinV, horthV, hdiagV⟩ := exists_orth_basis_nondeg 4 Vplus hdim_V BV hBV_symm hBV_nondeg
  have hcm_dec (c : cmCompositum F d) :
      c = algebraMap F (cmCompositum F d) (cmRealPart d c) +
        algebraMap F (cmCompositum F d) (cmImagPart d c) * sqrtNegDGen F d := by
    have hsp := cmPart_spec d c
    have h1 : (2 : cmCompositum F d) * algebraMap F (cmCompositum F d) (cmRealPart d c) = c + star c := by
      simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : cmCompositum F d) ≠ 0)] using congrArg ((2 : cmCompositum F d) * ·) hsp.1
    have h2 : (2 * sqrtNegDGen F d) * algebraMap F (cmCompositum F d) (cmImagPart d c) = c - star c := by
      simpa [mul_div_cancel₀ _ (mul_ne_zero (two_ne_zero : (2 : cmCompositum F d) ≠ 0) hsqrt_ne)] using
        congrArg ((2 * sqrtNegDGen F d) * ·) hsp.2
    apply mul_left_cancel₀ (two_ne_zero : (2 : cmCompositum F d) ≠ 0)
    calc (2 : cmCompositum F d) * c = (c + star c) + (c - star c) := by ring
      _ = (2 : cmCompositum F d) * (algebraMap F (cmCompositum F d) (cmRealPart d c) +
          algebraMap F (cmCompositum F d) (cmImagPart d c) * sqrtNegDGen F d) := by linear_combination h1.symm + h2.symm
  have hlinE : LinearIndependent (cmCompositum F d) (fun i ↦ (eV i).1) :=
    Fintype.linearIndependent_iff.mpr fun c hc ↦ by
      have hs1 : ∑ i : Fin 4, algebraMap F (cmCompositum F d) (cmRealPart d (c i)) • (eV i).1 +
          sqrtNegDGen F d • ∑ i : Fin 4, algebraMap F (cmCompositum F d) (cmImagPart d (c i)) • (eV i).1 = 0 := by
        calc _ = ∑ i : Fin 4, (algebraMap F (cmCompositum F d) (cmRealPart d (c i)) +
                algebraMap F (cmCompositum F d) (cmImagPart d (c i)) * sqrtNegDGen F d) • (eV i).1 := by
              rw [Finset.smul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [add_smul, smul_smul, mul_comm (sqrtNegDGen F d)]
          _ = 0 := by simp_rw [← hcm_dec]; exact hc
      let x1 : Vplus := ∑ i : Fin 4, cmRealPart d (c i) • eV i
      let x2 : Vplus := ∑ i : Fin 4, cmImagPart d (c i) • eV i
      have hx1_eq : x1.1 = -((equivPM x2).1) := by
        have hval1 : x1.1 = ∑ i : Fin 4, algebraMap F (cmCompositum F d) (cmRealPart d (c i)) • (eV i).1 := by
          simp only [x1, Submodule.coe_sum, SetLike.val_smul]
          exact Finset.sum_congr rfl fun i _ ↦ (algebraMap_smul (cmCompositum F d) _ _).symm
        have hval2 : (equivPM x2).1 =
            sqrtNegDGen F d • ∑ i : Fin 4, algebraMap F (cmCompositum F d) (cmImagPart d (c i)) • (eV i).1 := by
          simp only [equivPM, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, x2, Submodule.coe_sum, SetLike.val_smul]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ (algebraMap_smul (cmCompositum F d) _ _).symm
        rw [hval1, hval2]; exact eq_neg_of_add_eq_zero_left hs1
      have hx1_bot : x1.1 = 0 := (Submodule.mem_bot F).mp (hdisj ▸ (show x1.1 ∈ Vplus ⊓ Vminus from ⟨x1.2, hx1_eq ▸ Vminus.neg_mem (equivPM x2).2⟩))
      have ha0 := Fintype.linearIndependent_iff.mp hlinV (fun i ↦ cmRealPart d (c i)) (Subtype.ext hx1_bot)
      have hx2_bot : (equivPM x2).1 = 0 := by rw [← neg_eq_zero, ← hx1_eq, hx1_bot]
      have hx2_0 : x2 = 0 := equivPM.map_eq_zero_iff.mp (Subtype.ext hx2_bot)
      have hb0 := Fintype.linearIndependent_iff.mp hlinV (fun i ↦ cmImagPart d (c i)) hx2_0
      intro i; rw [hcm_dec (c i), ha0 i, hb0 i]; simp
  have hcs_add (x y : carayolAlg D (cmCompositum F d)) : carayolStar (x + y) = carayolStar x + carayolStar y :=
    QuaternionAlgebra.ext (star_add _ _) (by simp [carayolStar, star_add]; ring)
      (by simp [carayolStar, star_add]; ring) (by simp [carayolStar, star_add]; ring)
  have hz_mul_plus (z : Vplus) : z.1 * carayolStar z.1 = algebraMap F (cmCompositum F d) (BV z z) • β.val := by
    have hSz : β.val * σ z.1 = u₀.val • z.1 := by
      simpa [S, smul_smul, u₀.ne_zero] using congrArg (u₀.val • ·) ((hVplus_mem z.1).mp z.2)
    have hσz : σ z.1 = u₀.val • ((β⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val * z.1) := by
      have h := congrArg ((β⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val * ·) hSz
      rwa [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_smul_comm] at h
    have hst_βinv : star (β⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val = (u₀.val * star u₀.val)⁻¹ • β.val := by
      have hm : star β.val * star (β⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val = 1 := by
        rw [← star_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, star_one]
      have h2 := congrArg (β.val * ·) hm
      rw [mul_one, ← mul_assoc, quat_mul_star_eq_nrd', hre_smul, ← hu₀, smul_mul_assoc, one_mul] at h2
      have h3 := congrArg ((u₀.val * star u₀.val)⁻¹ • ·) h2
      rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero u₀.ne_zero (star_ne_zero.mpr u₀.ne_zero)), one_smul] at h3
    have hcs : carayolStar z.1 = u₀.val • (star z.1 * star (β⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val) := by
      rw [hcarayolStar_eq, hσz, hstar_smul, star_mul]
    rw [hcs, mul_smul_comm, ← mul_assoc, quat_mul_star_eq_nrd', hre_smul, hst_βinv,
      smul_mul_assoc, one_mul, smul_smul, smul_smul]
    have hcoef : u₀.val * quatNrd z.1 * (u₀.val * star u₀.val)⁻¹ = B_E z.1 z.1 := by
      have htr : quatTrd (z.1 * star z.1) = 2 * quatNrd z.1 := by
        rw [quat_mul_star_eq_nrd']; simp [quatTrd, two_mul]
      dsimp [B_E]; rw [htr]; field_simp [u₀.ne_zero, star_ne_zero.mpr u₀.ne_zero]
    rw [hcoef, ← hBE_eq_F z z]; rfl
  refine ⟨fun i ↦ (eV i).1, d_c, hlinE, fun x₀ x₁ x₂ x₃ ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · let z : Vplus := x₀ • eV 0 + x₁ • eV 1 + x₂ • eV 2 + x₃ • eV 3
    have hsm (r : F) (v : carayolAlg D (cmCompositum F d)) :
        r • v = algebraMap F (cmCompositum F d) r • v :=
      (algebraMap_smul (cmCompositum F d) r v).symm
    have hz_eq : z.1 = algebraMap F (cmCompositum F d) x₀ • (eV 0).1 +
        algebraMap F (cmCompositum F d) x₁ • (eV 1).1 +
        algebraMap F (cmCompositum F d) x₂ • (eV 2).1 +
        algebraMap F (cmCompositum F d) x₃ • (eV 3).1 := by
      simp only [z, Submodule.coe_add, SetLike.val_smul]
      rw [hsm x₀, hsm x₁, hsm x₂, hsm x₃]
    have hBVz : BV z z = d_c 0 * x₀ ^ 2 + d_c 1 * x₁ ^ 2 + d_c 2 * x₂ ^ 2 + d_c 3 * x₃ ^ 2 := by
      have hfin : z = ∑ i : Fin 4, (![x₀, x₁, x₂, x₃] i) • eV i := by rw [Fin.sum_univ_four]; simp [z]
      rw [hfin]; simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [Fin.sum_univ_four]; simp only [Fin.sum_univ_four, horthV (0 : Fin 4) 1 (by decide),
        horthV (0 : Fin 4) 2 (by decide), horthV (0 : Fin 4) 3 (by decide), horthV (1 : Fin 4) 0 (by decide),
        horthV (1 : Fin 4) 2 (by decide), horthV (1 : Fin 4) 3 (by decide), horthV (2 : Fin 4) 0 (by decide),
        horthV (2 : Fin 4) 1 (by decide), horthV (2 : Fin 4) 3 (by decide), horthV (3 : Fin 4) 0 (by decide),
        horthV (3 : Fin 4) 1 (by decide), horthV (3 : Fin 4) 2 (by decide), hdiagV,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    dsimp only; rw [← hz_eq, hz_mul_plus z, hBVz]
  · have hadd : (eV i + eV j).1 * carayolStar (eV i + eV j).1 =
        (eV i).1 * carayolStar (eV i).1 + (eV i).1 * carayolStar (eV j).1 +
        (eV j).1 * carayolStar (eV i).1 + (eV j).1 * carayolStar (eV j).1 := by
      simp only [Submodule.coe_add, hcs_add, mul_add, add_mul]; abel
    have hbv : BV (eV i + eV j) (eV i + eV j) = BV (eV i) (eV i) + 2 * BV (eV i) (eV j) + BV (eV j) (eV j) := by
      simp only [map_add, LinearMap.add_apply, hBV_symm (eV j) (eV i)]; ring
    have heq := hz_mul_plus (eV i + eV j)
    rw [hadd, hz_mul_plus (eV i), hz_mul_plus (eV j), hbv, map_add, map_add, map_mul, map_ofNat] at heq
    have hsum : (eV i).1 * carayolStar (eV j).1 + (eV j).1 * carayolStar (eV i).1 =
        (2 * algebraMap F (cmCompositum F d) (BV (eV i) (eV j))) • β.val := by
      calc (eV i).1 * carayolStar (eV j).1 + (eV j).1 * carayolStar (eV i).1
          = ((algebraMap F (cmCompositum F d) (BV (eV i) (eV i)) • β.val + (eV i).1 * carayolStar (eV j).1 +
              (eV j).1 * carayolStar (eV i).1 + algebraMap F (cmCompositum F d) (BV (eV j) (eV j)) • β.val) -
              algebraMap F (cmCompositum F d) (BV (eV i) (eV i)) • β.val) -
              algebraMap F (cmCompositum F d) (BV (eV j) (eV j)) • β.val := by abel
        _ = (((algebraMap F (cmCompositum F d) (BV (eV i) (eV i)) +
                2 * algebraMap F (cmCompositum F d) (BV (eV i) (eV j)) +
                algebraMap F (cmCompositum F d) (BV (eV j) (eV j))) • β.val) -
              algebraMap F (cmCompositum F d) (BV (eV i) (eV i)) • β.val) -
              algebraMap F (cmCompositum F d) (BV (eV j) (eV j)) • β.val := by rw [heq]
        _ = (2 * algebraMap F (cmCompositum F d) (BV (eV i) (eV j))) • β.val := by module
    rw [hsum]; by_cases hij : i = j
    · subst hij; simp [hdiagV i]
    · simp [hij, horthV i j hij]
  · change B_E (eV i).1 (eV j).1 = _
    rw [← hBE_eq_F (eV i) (eV j)]
    change algebraMap F (cmCompositum F d) (BV (eV i) (eV j)) = _
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, hdiagV i]
    · simp only [hij, ↓reduceIte, map_zero, horthV i j hij]

end VPlusAux

end Lib.HilbertGalois.Carayol
