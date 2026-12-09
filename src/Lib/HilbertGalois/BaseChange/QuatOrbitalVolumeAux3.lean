module

public import Lib.HilbertGalois.BaseChange.QuatOrbitalRegrouping
import Lib.HilbertGalois.BaseChange.QuatOrbitalVolumeAux1
import Lib.HilbertGalois.BaseChange.QuatOrbitalVolumeAux2
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Auxiliary finiteness of `(H_γ ∩ T₀) / Fˣ` for `QuatOrbitalVolume`

Extracts the `0 < Z.relIndex (H ⊓ T₀)` half of `finite_centralizer_classSet`.
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section OrbitalVolumeAux3

variable {F : Type} [Field F] [NumberField F]

lemma volumeAux_pos_relIndex_Z_inf [NumberField.IsTotallyReal F] (D : QuatAlg F)
    (hD : D.IsDefiniteQuat)
    (φ : ∀ u : New.FinPlace F,
      D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (γ : D.Carrierˣ) (hreg : (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val)
    (A : Subgroup D.QuatAdelic) (T₀ : Subgroup A)
    (hT₀_loc : ∀ t ∈ T₀, ∀ u : New.FinPlace F,
      Units.map (φ u).toMonoidHom (D.evalAt u t.1) ∈
        locCompactModCenter (Units.map (φ u).toMonoidHom (D.evalAt u (D.diagEmb γ)))) :
    let H := ((globalTwistedCent D (MonoidHom.id _) γ).map D.diagEmb).subgroupOf A
    let Z := ((quatCenterSubgroup D).map D.diagEmb).subgroupOf A
    0 < Z.relIndex (H ⊓ T₀) := by
  classical
  intro H Z
  have hsq := volumeAux_quatImSq_ne_of_reg hreg
  let γ_im : D.Carrier := ⟨0, γ.val.imI, γ.val.imJ, γ.val.imK⟩
  have hγ_im_sq : γ_im * γ_im = (γ.val.re ^ 2 - D.nrd γ.val : F) • (1 : D.Carrier) := by
    have hn : D.nrd γ.val = γ.val.re ^ 2 - (D.a * γ.val.imI ^ 2 + D.b * γ.val.imJ ^ 2 -
        D.a * D.b * γ.val.imK ^ 2) := by change (γ.val * star γ.val).re = _; simp [QuaternionAlgebra.re_mul]; ring
    rw [hn]; ext <;> simp [γ_im] <;> ring
  have h_eq_im : ∀ x : D.Carrierˣ, x * γ = γ * x →
      ∃ β : F, x.val = x.val.re • (1 : D.Carrier) + β • γ_im := fun x hx ↦ by
    obtain ⟨β, hI, hJ, hK⟩ := volumeAux_exists_im_eq_mul_quat two_ne_zero D.ha D.hb γ.val x.val hsq
      (congrArg Units.val hx)
    exact ⟨β, QuaternionAlgebra.ext (by simp [γ_im]) (by simpa [γ_im] using hI)
      (by simpa [γ_im] using hJ) (by simpa [γ_im] using hK)⟩
  have hnrd_alg (c : F) : D.nrd (algebraMap F D.Carrier c) = c ^ 2 := by
    change (algebraMap F D.Carrier c * star (algebraMap F D.Carrier c)).re = c ^ 2
    simp [Algebra.algebraMap_eq_smul_one]; ring
  let u_h (x : D.Carrierˣ) : D.Carrierˣ :=
    x ^ 2 * (Units.map (algebraMap F D.Carrier).toMonoidHom (x.isUnit.map D.nrd.toMonoidHom).unit)⁻¹
  have hu_nrd (x : D.Carrierˣ) : D.nrd (u_h x).val = 1 := by
    have hx0 : D.nrd x.val ≠ 0 := (x.isUnit.map D.nrd.toMonoidHom).ne_zero
    have hu_inv : ((Units.map (algebraMap F D.Carrier).toMonoidHom
        (x.isUnit.map D.nrd.toMonoidHom).unit)⁻¹).val = algebraMap F D.Carrier (D.nrd x.val)⁻¹ := by
      simp
    change D.nrd (x.val ^ 2 * ((Units.map (algebraMap F D.Carrier).toMonoidHom
      (x.isUnit.map D.nrd.toMonoidHom).unit)⁻¹).val) = 1
    rw [map_mul, map_pow, hu_inv, hnrd_alg, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hx0)]
  let h₀ (h : ↥(H ⊓ T₀)) : D.Carrierˣ := h.2.1.choose
  have hh₀_cent (h : ↥(H ⊓ T₀)) : h₀ h ∈ globalTwistedCent D (MonoidHom.id _) γ := h.2.1.choose_spec.1
  have hh₀_eq (h : ↥(H ⊓ T₀)) : D.diagEmb (h₀ h) = h.1.1 := h.2.1.choose_spec.2
  have hu_re_int (h : ↥(H ⊓ T₀)) : IsIntegral ℤ (2 * (u_h (h₀ h)).val.re) := by
    refine New.algebraMap_mem_Ô.mp (New.mem_Ô.mpr fun u ↦ ?_)
    let f := algebraMap F (New.LocField u)
    have hM_mem : Units.map (φ u).toMonoidHom (D.evalAt u (D.diagEmb (h₀ h))) ∈
        locCompactModCenter (Units.map (φ u).toMonoidHom (D.evalAt u (D.diagEmb γ))) := by
      simpa [hh₀_eq h] using hT₀_loc h.1 h.2.2 u
    have hbd := volumeAux_locCompactModCenter_trace_sq_div_det_le_one D φ γ hreg u hM_mem
    let M := Units.map (φ u).toMonoidHom (D.evalAt u (D.diagEmb (h₀ h)))
    have hM_eq : M.val = φ u (quatMap f (h₀ h).val) := rfl
    have htd := volumeAux_trace_det_quatMap (φ u) (h₀ h).val
    rw [← hM_eq] at htd
    have hu_re_eq : 2 * (u_h (h₀ h)).val.re = (2 * (h₀ h).val.re) ^ 2 / D.nrd (h₀ h).val - 2 := by
      have hn_eq : D.nrd (h₀ h).val = (h₀ h).val.re ^ 2 - (D.a * (h₀ h).val.imI ^ 2 + D.b * (h₀ h).val.imJ ^ 2 -
          D.a * D.b * (h₀ h).val.imK ^ 2) := by change ((h₀ h).val * star (h₀ h).val).re = _; simp [QuaternionAlgebra.re_mul]; ring
      have hre2 : ((h₀ h).val ^ 2).re = (h₀ h).val.re ^ 2 + (D.a * (h₀ h).val.imI ^ 2 + D.b * (h₀ h).val.imJ ^ 2 -
          D.a * D.b * (h₀ h).val.imK ^ 2) := by
        rw [sq]; simp [QuaternionAlgebra.re_mul]; ring
      have hre_u : (u_h (h₀ h)).val.re = ((h₀ h).val ^ 2).re * (D.nrd (h₀ h).val)⁻¹ := by
        simp [u_h, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
      rw [hre_u, hre2, hn_eq]
      have hn0 : (h₀ h).val.re ^ 2 - (D.a * (h₀ h).val.imI ^ 2 + D.b * (h₀ h).val.imJ ^ 2 -
          D.a * D.b * (h₀ h).val.imK ^ 2) ≠ 0 := hn_eq ▸ ((h₀ h).isUnit.map D.nrd.toMonoidHom).ne_zero
      field_simp [hn0]; ring
    have hfeq : f (2 * (u_h (h₀ h)).val.re) = M.val.trace ^ 2 / M.val.det - 2 := by
      rw [hu_re_eq, map_sub, map_div₀, map_pow, map_ofNat, htd.1, htd.2]
    change Valued.v (f (2 * (u_h (h₀ h)).val.re)) ≤ 1
    rw [hfeq]
    exact (Valuation.map_sub _ _ _).trans (max_le hbd (New.mem_LocInt.mp (natCast_mem (New.LocInt u) 2)))
  have hu_re_fin : (Set.range fun h : ↥(H ⊓ T₀) ↦ (u_h (h₀ h)).val.re).Finite := by
    refine (Embeddings.finite_of_norm_le F ℂ 2 |>.image (· / 2)).subset ?_
    rintro _ ⟨h, rfl⟩
    refine ⟨2 * (u_h (h₀ h)).val.re, ⟨hu_re_int h, fun ψ ↦ ?_⟩, by ring⟩
    let τ := InfinitePlace.mk ψ; let ψr := Lib.HilbertModularForms.realEmb τ
    obtain ⟨ha, hb⟩ := volumeAux_definite_real_ab D hD ψr
    have hψ : ‖ψ (u_h (h₀ h)).val.re‖ = |ψr (u_h (h₀ h)).val.re| := by
      have h1 := InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal τ) (u_h (h₀ h)).val.re
      have h2 := congrFun (congrArg DFunLike.coe (InfinitePlace.embedding_mk_eq_of_isReal
        (IsTotallyReal.complexEmbedding_isReal ψ))) (u_h (h₀ h)).val.re
      rw [← h2, ← h1, Complex.norm_real]; rfl
    have hsum : ψr (u_h (h₀ h)).val.re ^ 2 + (-ψr D.a) * ψr (u_h (h₀ h)).val.imI ^ 2 +
        (-ψr D.b) * ψr (u_h (h₀ h)).val.imJ ^ 2 +
        (-ψr D.a) * (-ψr D.b) * ψr (u_h (h₀ h)).val.imK ^ 2 = 1 := by
      have hnrd : D.nrd (u_h (h₀ h)).val = (u_h (h₀ h)).val.re ^ 2 -
          D.a * (u_h (h₀ h)).val.imI ^ 2 - D.b * (u_h (h₀ h)).val.imJ ^ 2 +
          D.a * D.b * (u_h (h₀ h)).val.imK ^ 2 := by
        change ((u_h (h₀ h)).val * star (u_h (h₀ h)).val).re = _; simp [QuaternionAlgebra.re_mul]; ring
      have := congrArg ψr (hnrd.symm.trans (hu_nrd (h₀ h)))
      simp only [map_add, map_sub, map_mul, map_pow, map_one] at this; linarith
    have hsq1 : ψr (u_h (h₀ h)).val.re ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (neg_pos.mpr ha).le (sq_nonneg (ψr (u_h (h₀ h)).val.imI)),
        mul_nonneg (neg_pos.mpr hb).le (sq_nonneg (ψr (u_h (h₀ h)).val.imJ)),
        mul_nonneg (mul_pos (neg_pos.mpr ha) (neg_pos.mpr hb)).le (sq_nonneg (ψr (u_h (h₀ h)).val.imK))]
    rw [map_mul, map_ofNat, norm_mul, Complex.norm_ofNat, hψ]
    have habs : |ψr (u_h (h₀ h)).val.re| ≤ 1 := by rw [← sq_abs] at hsq1; nlinarith [abs_nonneg (ψr (u_h (h₀ h)).val.re)]
    linarith
  have hu_fin : (Set.range fun h : ↥(H ⊓ T₀) ↦ u_h (h₀ h)).Finite := by
    have hcomm_u (h : ↥(H ⊓ T₀)) : u_h (h₀ h) * γ = γ * u_h (h₀ h) := by
      have h0c : h₀ h * γ = γ * h₀ h := by
        have hc : (h₀ h)⁻¹ * γ * h₀ h = γ := hh₀_cent h
        calc h₀ h * γ = h₀ h * ((h₀ h)⁻¹ * γ * h₀ h) := by rw [hc]
          _ = γ * h₀ h := by group
      have hcc : Units.map (algebraMap F D.Carrier).toMonoidHom (((h₀ h).isUnit.map D.nrd.toMonoidHom).unit⁻¹) * γ =
          γ * Units.map (algebraMap F D.Carrier).toMonoidHom (((h₀ h).isUnit.map D.nrd.toMonoidHom).unit⁻¹) :=
        Units.ext (Algebra.commutes _ _)
      dsimp only [u_h]
      rw [map_inv] at hcc
      rw [mul_assoc, hcc, ← mul_assoc, sq, mul_assoc (h₀ h), h0c, ← mul_assoc, h0c]; group
    let d := D.a * γ.val.imI ^ 2 + D.b * γ.val.imJ ^ 2 - D.a * D.b * γ.val.imK ^ 2
    have h_pair (h : ↥(H ⊓ T₀)) : ∃ a ∈ Set.range (fun h' : ↥(H ⊓ T₀) ↦ (u_h (h₀ h')).val.re),
        ∃ β : F, β ^ 2 = (a ^ 2 - 1) / d ∧ (u_h (h₀ h)).val = a • (1 : D.Carrier) + β • γ_im := by
      obtain ⟨β, hβ⟩ := h_eq_im (u_h (h₀ h)) (hcomm_u h)
      refine ⟨_, ⟨h, rfl⟩, β, ?_, hβ⟩
      have h1 := hu_nrd (h₀ h); rw [hβ] at h1
      have hdn : D.nrd ((u_h (h₀ h)).val.re • (1 : D.Carrier) + β • γ_im) =
          (u_h (h₀ h)).val.re ^ 2 - d * β ^ 2 := by
        change (((u_h (h₀ h)).val.re • (1 : D.Carrier) + β • γ_im) * star _).re = _
        simp [γ_im, QuaternionAlgebra.re_mul]; ring
      rw [hdn] at h1
      exact (eq_div_iff (show d ≠ 0 from hsq)).mpr (by rw [← h1]; ring)
    have hroot_fin (a : F) : {β : F | β ^ 2 = (a ^ 2 - 1) / d}.Finite := by
      by_cases hex : ∃ β₀ : F, β₀ ^ 2 = (a ^ 2 - 1) / d
      · obtain ⟨β₀, hβ₀⟩ := hex
        refine (Set.Finite.insert β₀ (Set.finite_singleton (-β₀))).subset fun β hβ ↦ ?_
        change β ^ 2 = (a ^ 2 - 1) / d at hβ; rw [← hβ₀] at hβ
        rcases mul_eq_zero.mp (by linear_combination hβ : (β - β₀) * (β + β₀) = 0) with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
      · simp [not_exists.mp hex]
    let S_pair := Σ a : Set.range (fun h' : ↥(H ⊓ T₀) ↦ (u_h (h₀ h')).val.re),
        {β : F // β ^ 2 = (a.1 ^ 2 - 1) / d}
    have : Finite (Set.range (fun h' : ↥(H ⊓ T₀) ↦ (u_h (h₀ h')).val.re)) := hu_re_fin.to_subtype
    have : ∀ a : Set.range (fun h' : ↥(H ⊓ T₀) ↦ (u_h (h₀ h')).val.re),
        Finite {β : F // β ^ 2 = (a.1 ^ 2 - 1) / d} := fun a ↦ (hroot_fin a.1).to_subtype
    have hS_pair : (Set.univ : Set S_pair).Finite := Set.finite_univ
    refine (hS_pair.image (fun p : S_pair ↦ p.1.1 • (1 : D.Carrier) + p.2.1 • γ_im)).subset (by
      rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩; obtain ⟨a, ha, β, hβ, hval⟩ := h_pair h
      exact ⟨⟨⟨a, ha⟩, ⟨β, hβ⟩⟩, Set.mem_univ _, hval.symm⟩) |>.of_finite_image
      (fun x _ y _ hxy ↦ Units.val_injective hxy)
  let U_set := Set.range fun h : ↥(H ⊓ T₀) ↦ u_h (h₀ h)
  let : Finite U_set := hu_fin.to_subtype
  let Z_sub := Z.subgroupOf (H ⊓ T₀)
  let Q_Z := ↥(H ⊓ T₀) ⧸ Z_sub
  let q₀ (u : U_set) : Q_Z := QuotientGroup.mk u.2.choose
  let f_Z : Q_Z → U_set × Bool := fun q ↦
    let u : U_set := ⟨u_h (h₀ q.out), ⟨q.out, rfl⟩⟩; (u, decide (q = q₀ u))
  have hfZ_inj : Function.Injective f_Z := by
    intro q₁ q₂ hq
    have hu_eq : u_h (h₀ q₁.out) = u_h (h₀ q₂.out) := congrArg (fun p : U_set × Bool ↦ p.1.1) hq
    let u₁ : U_set := ⟨u_h (h₀ q₁.out), ⟨q₁.out, rfl⟩⟩
    let u₂ : U_set := ⟨u_h (h₀ q₂.out), ⟨q₂.out, rfl⟩⟩
    have hb_eq : decide (q₁ = q₀ u₁) = decide (q₂ = q₀ u₂) := congrArg Prod.snd hq
    have hu₁₂ : u₁ = u₂ := Subtype.ext hu_eq
    by_cases h1 : q₁ = q₀ u₁
    · by_cases h2 : q₂ = q₀ u₂
      · rw [h1, h2, hu₁₂]
      · exfalso; rw [decide_eq_true h1, decide_eq_false h2] at hb_eq; cases hb_eq
    · have h2 : q₂ ≠ q₀ u₂ := fun h2' ↦ by
        rw [decide_eq_false h1, decide_eq_true h2'] at hb_eq; cases hb_eq
      let b₀ := u₁.2.choose
      have hb₀_u : u_h (h₀ b₀) = u_h (h₀ q₁.out) := u₁.2.choose_spec
      have hcomm_γ : ∀ x : ↥(H ⊓ T₀), h₀ x * γ = γ * h₀ x := fun x ↦ by
        have hc : (h₀ x)⁻¹ * γ * h₀ x = γ := hh₀_cent x
        calc h₀ x * γ = h₀ x * ((h₀ x)⁻¹ * γ * h₀ x) := by rw [hc]
          _ = γ * h₀ x := by group
      have hcomm_pair : ∀ x y : ↥(H ⊓ T₀), h₀ x * h₀ y = h₀ y * h₀ x := fun x y ↦ Units.ext <|
        volumeAux_commute_of_commute_quat two_ne_zero D.ha D.hb hsq
          (congrArg Units.val (hcomm_γ x)) (congrArg Units.val (hcomm_γ y))
      have hw_pure : ∀ (q : Q_Z), q ≠ q₀ u₁ → u_h (h₀ q.out) = u_h (h₀ b₀) →
          ∃ β : F, β ≠ 0 ∧ (h₀ q.out * (h₀ b₀)⁻¹).val = β • γ_im := fun q hnq huq ↦ by
        let w := h₀ q.out * (h₀ b₀)⁻¹
        have hw_cent : w * γ = γ * w := by
          have h1c := hcomm_γ q.out
          have h2c := hcomm_γ b₀
          have h2inv : (h₀ b₀)⁻¹ * γ = γ * (h₀ b₀)⁻¹ := by
            calc (h₀ b₀)⁻¹ * γ
                = (h₀ b₀)⁻¹ * (γ * (h₀ b₀ * (h₀ b₀)⁻¹)) := by rw [mul_inv_cancel, mul_one]
              _ = (h₀ b₀)⁻¹ * (h₀ b₀ * γ * (h₀ b₀)⁻¹) := by rw [← mul_assoc γ, ← h2c]
              _ = ((h₀ b₀)⁻¹ * h₀ b₀) * γ * (h₀ b₀)⁻¹ := by rw [← mul_assoc, ← mul_assoc]
              _ = γ * (h₀ b₀)⁻¹ := by rw [inv_mul_cancel, one_mul]
          calc h₀ q.out * (h₀ b₀)⁻¹ * γ = h₀ q.out * ((h₀ b₀)⁻¹ * γ) := by rw [mul_assoc]
            _ = h₀ q.out * (γ * (h₀ b₀)⁻¹) := by rw [h2inv]
            _ = (h₀ q.out * γ) * (h₀ b₀)⁻¹ := by rw [← mul_assoc]
            _ = (γ * h₀ q.out) * (h₀ b₀)⁻¹ := by rw [h1c]
            _ = γ * (h₀ q.out * (h₀ b₀)⁻¹) := by rw [mul_assoc]
        obtain ⟨β, hw_eq⟩ := h_eq_im w hw_cent
        have huw : u_h w = 1 := by
          have hinv_c : (h₀ b₀)⁻¹ * h₀ q.out = h₀ q.out * (h₀ b₀)⁻¹ := by
            calc (h₀ b₀)⁻¹ * h₀ q.out
                = (h₀ b₀)⁻¹ * (h₀ q.out * (h₀ b₀ * (h₀ b₀)⁻¹)) := by rw [mul_inv_cancel, mul_one]
              _ = (h₀ b₀)⁻¹ * (h₀ b₀ * h₀ q.out * (h₀ b₀)⁻¹) := by rw [← mul_assoc (h₀ q.out), ← hcomm_pair b₀ q.out]
              _ = ((h₀ b₀)⁻¹ * h₀ b₀) * h₀ q.out * (h₀ b₀)⁻¹ := by rw [← mul_assoc, ← mul_assoc]
              _ = h₀ q.out * (h₀ b₀)⁻¹ := by rw [inv_mul_cancel, one_mul]
          have hw2 : w ^ 2 = (h₀ q.out) ^ 2 * ((h₀ b₀) ^ 2)⁻¹ := by
            dsimp only [w]; rw [sq, sq, sq, mul_inv_rev]
            calc (h₀ q.out * (h₀ b₀)⁻¹) * (h₀ q.out * (h₀ b₀)⁻¹)
                = h₀ q.out * ((h₀ b₀)⁻¹ * h₀ q.out) * (h₀ b₀)⁻¹ := by
                    rw [mul_assoc (h₀ q.out), ← mul_assoc (h₀ b₀)⁻¹, ← mul_assoc (h₀ q.out)]
              _ = h₀ q.out * (h₀ q.out * (h₀ b₀)⁻¹) * (h₀ b₀)⁻¹ := by rw [hinv_c]
              _ = (h₀ q.out * h₀ q.out) * ((h₀ b₀)⁻¹ * (h₀ b₀)⁻¹) := by rw [← mul_assoc (h₀ q.out), mul_assoc (h₀ q.out * h₀ q.out)]
          have hnrd_w : (w.isUnit.map D.nrd.toMonoidHom).unit =
              ((h₀ q.out).isUnit.map D.nrd.toMonoidHom).unit * (((h₀ b₀).isUnit.map D.nrd.toMonoidHom).unit)⁻¹ := by
            ext; simp [w, QuatAlg.nrd, map_mul]
          dsimp only [u_h]; rw [hw2, hnrd_w, map_mul, map_inv, mul_inv_rev, inv_inv]
          let zq := Units.map (algebraMap F D.Carrier).toMonoidHom ((h₀ q.out).isUnit.map D.nrd.toMonoidHom).unit
          let zb := Units.map (algebraMap F D.Carrier).toMonoidHom ((h₀ b₀).isUnit.map D.nrd.toMonoidHom).unit
          have hzq_c : ∀ x : D.Carrierˣ, zq * x = x * zq := fun x ↦ Units.ext (Algebra.commutes _ _)
          have hzb_c : ∀ x : D.Carrierˣ, zb * x = x * zb := fun x ↦ Units.ext (Algebra.commutes _ _)
          have hzq_inv_c : ∀ x : D.Carrierˣ, x * zq⁻¹ = zq⁻¹ * x := fun x ↦
            Units.ext (Algebra.commutes _ _).symm
          change (h₀ q.out ^ 2 * (h₀ b₀ ^ 2)⁻¹) * (zb * zq⁻¹) = 1
          have hstep1 : (h₀ q.out ^ 2 * (h₀ b₀ ^ 2)⁻¹) * (zb * zq⁻¹) =
              (h₀ q.out ^ 2 * zq⁻¹) * (zb * (h₀ b₀ ^ 2)⁻¹) := by
            calc (h₀ q.out ^ 2 * (h₀ b₀ ^ 2)⁻¹) * (zb * zq⁻¹)
                = h₀ q.out ^ 2 * ((h₀ b₀ ^ 2)⁻¹ * zb * zq⁻¹) := by rw [mul_assoc, mul_assoc ((h₀ b₀ ^ 2)⁻¹)]
              _ = h₀ q.out ^ 2 * (zb * (h₀ b₀ ^ 2)⁻¹ * zq⁻¹) := by rw [← hzb_c ((h₀ b₀ ^ 2)⁻¹)]
              _ = h₀ q.out ^ 2 * (zb * ((h₀ b₀ ^ 2)⁻¹ * zq⁻¹)) := by rw [mul_assoc zb]
              _ = h₀ q.out ^ 2 * (zb * (zq⁻¹ * (h₀ b₀ ^ 2)⁻¹)) := by rw [hzq_inv_c ((h₀ b₀ ^ 2)⁻¹)]
              _ = h₀ q.out ^ 2 * ((zb * zq⁻¹) * (h₀ b₀ ^ 2)⁻¹) := by rw [← mul_assoc zb]
              _ = h₀ q.out ^ 2 * ((zq⁻¹ * zb) * (h₀ b₀ ^ 2)⁻¹) := by rw [hzb_c zq⁻¹]
              _ = (h₀ q.out ^ 2 * zq⁻¹) * (zb * (h₀ b₀ ^ 2)⁻¹) := by rw [mul_assoc zq⁻¹, ← mul_assoc (h₀ q.out ^ 2)]
          have hstep2 : (h₀ q.out ^ 2 * zq⁻¹) * (zb * (h₀ b₀ ^ 2)⁻¹) =
              u_h (h₀ q.out) * (u_h (h₀ b₀))⁻¹ := by
            rw [show u_h (h₀ q.out) = h₀ q.out ^ 2 * zq⁻¹ from rfl,
              show (u_h (h₀ b₀))⁻¹ = zb * (h₀ b₀ ^ 2)⁻¹ from by
                dsimp only [u_h, zb]; rw [mul_inv_rev, inv_inv]]
          rw [hstep1, hstep2, huq, mul_inv_cancel]
        have hw2_sc : w.val * w.val = D.nrd w.val • (1 : D.Carrier) := by
          have hwn0 : D.nrd w.val ≠ 0 := (w.isUnit.map D.nrd.toMonoidHom).ne_zero
          have h_inv_map : ((Units.map (algebraMap F D.Carrier).toMonoidHom
              (w.isUnit.map D.nrd.toMonoidHom).unit)⁻¹).val = algebraMap F D.Carrier (D.nrd w.val)⁻¹ := by simp
          have hval := congrArg Units.val huw; dsimp only [u_h] at hval
          rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one, h_inv_map] at hval
          have h1 := congrArg (· * algebraMap F D.Carrier (D.nrd w.val)) hval
          rw [one_mul, mul_assoc, ← map_mul, inv_mul_cancel₀ hwn0,
            map_one, mul_one, Algebra.algebraMap_eq_smul_one, sq] at h1
          exact h1
        have hre_0 : w.val.re = 0 ∨ β = 0 := by
          have hprod : (w.val.re • (1 : D.Carrier) + β • γ_im) * (w.val.re • (1 : D.Carrier) + β • γ_im) =
              (w.val.re ^ 2 + β ^ 2 * (γ.val.re ^ 2 - D.nrd γ.val)) • (1 : D.Carrier) + (2 * w.val.re * β) • γ_im := by
            rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
              one_mul, one_mul, mul_one, hγ_im_sq, smul_smul]; ext <;> simp [γ_im] <;> ring
          rw [hw_eq, hprod] at hw2_sc
          have hI := congrArg QuaternionAlgebra.imI hw2_sc
          have hJ := congrArg QuaternionAlgebra.imJ hw2_sc
          have hK := congrArg QuaternionAlgebra.imK hw2_sc
          simp only [γ_im, QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imI_one,
            QuaternionAlgebra.imJ_add, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imJ_one,
            QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_smul, QuaternionAlgebra.imK_one,
            smul_eq_mul, mul_zero, zero_add] at hI hJ hK
          by_contra hne; push Not at hne
          have h2ab : 2 * w.val.re * β ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hne.1) hne.2
          exact hsq (by simp [mul_eq_zero.mp hI |>.resolve_left h2ab,
            mul_eq_zero.mp hJ |>.resolve_left h2ab, mul_eq_zero.mp hK |>.resolve_left h2ab])
        rcases hre_0 with h0 | h0
        · refine ⟨β, fun hβ0 ↦ ?_, by change w.val = β • γ_im; rw [hw_eq, h0, zero_smul, zero_add]⟩
          apply w.ne_zero; rw [hw_eq, h0, hβ0, zero_smul, zero_smul, add_zero]
        · exfalso; apply hnq
          rw [show q₀ u₁ = QuotientGroup.mk b₀ from rfl, ← QuotientGroup.out_eq' q, QuotientGroup.eq]
          have hw_re_ne : w.val.re ≠ 0 := fun hr0 ↦ w.ne_zero (by rw [hw_eq, hr0, h0, zero_smul, zero_smul, add_zero])
          have hw_sc : w = Units.map (algebraMap F D.Carrier).toMonoidHom
              ⟨w.val.re, (w.val.re)⁻¹, mul_inv_cancel₀ hw_re_ne, inv_mul_cancel₀ hw_re_ne⟩ := Units.ext <| by
            change w.val = algebraMap F D.Carrier w.val.re
            rw [Algebra.algebraMap_eq_smul_one]
            calc w.val = w.val.re • (1 : D.Carrier) + β • γ_im := hw_eq
              _ = w.val.re • 1 := by rw [h0, zero_smul, add_zero]
          change (q.out⁻¹ * b₀).1.1 ∈ (quatCenterSubgroup D).map D.diagEmb
          have heq : (q.out⁻¹ * b₀).1.1 = D.diagEmb w⁻¹ := by
            have hcomm_inv : (h₀ q.out)⁻¹ * h₀ b₀ = h₀ b₀ * (h₀ q.out)⁻¹ :=
              mul_left_cancel (a := h₀ q.out)
                (by rw [mul_inv_cancel_left, ← mul_assoc, hcomm_pair q.out b₀, mul_inv_cancel_right])
            rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_mul, Subgroup.coe_inv,
              ← hh₀_eq q.out, ← hh₀_eq b₀, ← map_inv, ← map_mul, hcomm_inv]
            simp only [w, mul_inv_rev, inv_inv]
          rw [heq]; exact ⟨w⁻¹, Subgroup.inv_mem _ ⟨_, hw_sc.symm⟩, rfl⟩
      obtain ⟨β₁, hβ₁0, hβ₁⟩ := hw_pure q₁ h1 hb₀_u.symm
      obtain ⟨β₂, hβ₂0, hβ₂⟩ := hw_pure q₂ (by rwa [hu₁₂]) (hu_eq.symm.trans hb₀_u.symm)
      rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂, QuotientGroup.eq]
      change (q₁.out⁻¹ * q₂.out).1.1 ∈ (quatCenterSubgroup D).map D.diagEmb
      have heq_w : (q₁.out⁻¹ * q₂.out).1.1 = D.diagEmb ((h₀ q₁.out * (h₀ b₀)⁻¹)⁻¹ * (h₀ q₂.out * (h₀ b₀)⁻¹)) := by
        have h1i : (h₀ q₁.out)⁻¹ * h₀ b₀ = h₀ b₀ * (h₀ q₁.out)⁻¹ :=
          mul_left_cancel (a := h₀ q₁.out)
            (by rw [mul_inv_cancel_left, ← mul_assoc, hcomm_pair q₁.out b₀, mul_inv_cancel_right])
        have heq_car : (h₀ q₁.out * (h₀ b₀)⁻¹)⁻¹ * (h₀ q₂.out * (h₀ b₀)⁻¹) = (h₀ q₁.out)⁻¹ * h₀ q₂.out := by
          calc (h₀ q₁.out * (h₀ b₀)⁻¹)⁻¹ * (h₀ q₂.out * (h₀ b₀)⁻¹)
              = h₀ b₀ * (h₀ q₁.out)⁻¹ * h₀ q₂.out * (h₀ b₀)⁻¹ := by
                  rw [mul_inv_rev, inv_inv, ← mul_assoc]
            _ = (h₀ q₁.out)⁻¹ * h₀ b₀ * h₀ q₂.out * (h₀ b₀)⁻¹ := by rw [← h1i]
            _ = (h₀ q₁.out)⁻¹ * (h₀ b₀ * h₀ q₂.out) * (h₀ b₀)⁻¹ := by rw [mul_assoc (h₀ q₁.out)⁻¹]
            _ = (h₀ q₁.out)⁻¹ * (h₀ q₂.out * h₀ b₀) * (h₀ b₀)⁻¹ := by rw [hcomm_pair b₀ q₂.out]
            _ = (h₀ q₁.out)⁻¹ * h₀ q₂.out := by
                rw [← mul_assoc (h₀ q₁.out)⁻¹, mul_assoc ((h₀ q₁.out)⁻¹ * h₀ q₂.out), mul_inv_cancel, mul_one]
        rw [heq_car, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_mul, Subgroup.coe_inv,
          ← hh₀_eq q₁.out, ← hh₀_eq q₂.out, map_mul, map_inv]
      rw [heq_w]
      let r := β₂ / β₁
      have hr0 : r ≠ 0 := div_ne_zero hβ₂0 hβ₁0
      have hr_eq : (h₀ q₂.out * (h₀ b₀)⁻¹).val = r • (h₀ q₁.out * (h₀ b₀)⁻¹).val := by
        rw [hβ₁, hβ₂, smul_smul, div_mul_cancel₀ _ hβ₁0]
      have hr_unit : (h₀ q₁.out * (h₀ b₀)⁻¹)⁻¹ * (h₀ q₂.out * (h₀ b₀)⁻¹) =
          Units.map (algebraMap F D.Carrier).toMonoidHom
            ⟨r, r⁻¹, mul_inv_cancel₀ hr0, inv_mul_cancel₀ hr0⟩ := Units.ext <| by
        rw [Units.val_mul, hr_eq, mul_smul_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, Units.coe_map]
        change r • (1 : D.Carrier) = algebraMap F D.Carrier r
        exact (Algebra.algebraMap_eq_smul_one r).symm
      exact ⟨_, ⟨_, hr_unit.symm⟩, rfl⟩
  let : Finite Q_Z := Finite.of_injective f_Z hfZ_inj
  exact Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)

end OrbitalVolumeAux3
end Lib.HilbertGalois.BaseChange
