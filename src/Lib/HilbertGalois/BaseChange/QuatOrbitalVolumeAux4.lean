module

public import Lib.HilbertGalois.BaseChange.QuatOrbitalRegrouping
import Lib.HilbertGalois.BaseChange.QuatOrbitalVolumeAux1
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Auxiliary base-change centralizer isomorphism for `QuatOrbitalVolume`

Extracts the proof of `centralizer_adelic_comm_and_baseChange_iso` parameterized by the adelic
centralizer subgroups.
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section OrbitalVolumeAux4

variable {F L : Type} [Field F] [NumberField F]

lemma volumeAux_centralizer_adelic_comm_and_baseChange_iso [NumberField.IsTotallyReal F]
    [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]
    (D : QuatAlg F) (hD : D.IsDefiniteQuat) {p : ℕ} (hp : p.Prime) [IsGalois F L]
    (hdeg : Module.finrank F L = p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (γ : D.Carrierˣ) (hreg : (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val)
    (δ : (baseChangeQuat D L).Carrierˣ)
    (hnorm : globalTwistedNorm D σ p δ = Units.map (quatMap (algebraMap F L)).toMonoidHom γ)
    (A_F : Subgroup D.QuatAdelic)
    (hA_F : ∀ t : D.QuatAdelic, t ∈ A_F ↔ t⁻¹ * D.diagEmb γ * t = D.diagEmb γ)
    (A_L : Subgroup (baseChangeQuat D L).QuatAdelic)
    (hA_L : ∀ t : (baseChangeQuat D L).QuatAdelic, t ∈ A_L ↔
      t⁻¹ * (baseChangeQuat D L).diagEmb δ * (galoisAdelic D σ).toMonoidHom t =
        (baseChangeQuat D L).diagEmb δ) :
    (∀ a ∈ A_F, ∀ b ∈ A_F, a * b = b * a) ∧
    Function.Injective (baseChangeAdelic D L) ∧
    A_F.map (baseChangeAdelic D L) = A_L ∧
    ((globalTwistedCent D (MonoidHom.id _) γ).map D.diagEmb).map (baseChangeAdelic D L) =
      (globalTwistedCent (baseChangeQuat D L) (galoisCarrier D σ) δ).map
        (baseChangeQuat D L).diagEmb ∧
    ((quatCenterSubgroup D).map D.diagEmb).map (baseChangeAdelic D L) =
      (globalTwistedCent (baseChangeQuat D L) (galoisCarrier D σ) δ ⊓
        quatCenterSubgroup (baseChangeQuat D L)).map (baseChangeQuat D L).diagEmb := by
  have _ := hD; have _ := hp
  let DL := baseChangeQuat D L
  let ι_L : D.Carrierˣ →* DL.Carrierˣ := Units.map (quatMap (algebraMap F L)).toMonoidHom
  let γ_L : DL.Carrierˣ := ι_L γ
  have hreg_L : (2 * γ_L.val.re) ^ 2 ≠ 4 * quatNrd γ_L.val := fun h0 ↦ hreg <|
    (algebraMap F L).injective (by
      have hγL : γ_L.val = quatMap (algebraMap F L) γ.val := rfl
      have h1 : (2 * γ_L.val.re) ^ 2 = algebraMap F L ((2 * γ.val.re) ^ 2) := by
        rw [hγL]; simp [quatMap, map_pow, map_mul, map_ofNat]
      have h2 : 4 * quatNrd γ_L.val = algebraMap F L (4 * quatNrd γ.val) := by
        have hnrd_map : quatNrd γ_L.val = algebraMap F L (quatNrd γ.val) := by
          change (quatMap (algebraMap F L) γ.val * star (quatMap (algebraMap F L) γ.val)).re =
            algebraMap F L (γ.val * star γ.val).re
          rw [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_mul]; simp [quatMap]
        rw [hnrd_map, map_mul, map_ofNat]
      rw [← h1, ← h2]; exact h0)
  have hsq_L := volumeAux_quatImSq_ne_of_reg hreg_L
  have hbc_diag (x : D.Carrierˣ) : baseChangeAdelic D L (D.diagEmb x) = DL.diagEmb (ι_L x) :=
    Units.ext (QuaternionAlgebra.ext (New.adeleMap_algebraMap _ _) (New.adeleMap_algebraMap _ _)
      (New.adeleMap_algebraMap _ _) (New.adeleMap_algebraMap _ _))
  have hgal_diag (x : DL.Carrierˣ) :
      galoisAdelic D σ (DL.diagEmb x) = DL.diagEmb (galoisCarrier D σ x) :=
    Units.ext (QuaternionAlgebra.ext
      (New.adeleMap_algebraMap _ _) (New.adeleMap_algebraMap _ _)
      (New.adeleMap_algebraMap _ _) (New.adeleMap_algebraMap _ _))
  have hgal_base (g : D.QuatAdelic) : galoisAdelic D σ (baseChangeAdelic D L g) = baseChangeAdelic D L g := by
    have h (y : New.𝔸f F) : New.adeleMap (σ : L →+* L) (New.finAdeleIncl F L y) = New.finAdeleIncl F L y := by
      rw [New.adeleMap_adeleMap, show (σ : L →+* L).comp (algebraMap F L) = algebraMap F L from RingHom.ext σ.commutes]
    exact Units.ext (QuaternionAlgebra.ext (h g.val.re) (h g.val.imI) (h g.val.imJ) (h g.val.imK))
  have hgalC_base (x : D.Carrierˣ) : galoisCarrier D σ (ι_L x) = ι_L x :=
    Units.ext (QuaternionAlgebra.ext (σ.commutes _) (σ.commutes _) (σ.commutes _) (σ.commutes _))
  have hgalC_pow (x : DL.Carrierˣ) : ((galoisCarrier D σ)^[p]) x = x := by
    have hp1 : σ ^ p = 1 := hσ_ord ▸ pow_orderOf_eq_one σ
    have hpow : ∀ n (y : DL.Carrierˣ), ((galoisCarrier D σ)^[n]) y = galoisCarrier D (σ ^ n) y := fun n ↦ by
      induction n with
      | zero => intro y; exact Units.ext (QuaternionAlgebra.ext rfl rfl rfl rfl)
      | succ n ih => intro y; rw [Function.iterate_succ_apply', ih, pow_succ']; exact Units.ext (QuaternionAlgebra.ext rfl rfl rfl rfl)
    rw [hpow, hp1]; exact Units.ext (QuaternionAlgebra.ext rfl rfl rfl rfl)
  have hgalA_pow (t : DL.QuatAdelic) : ((galoisAdelic D σ).toMonoidHom^[p]) t = t := by
    have hp1 : σ ^ p = 1 := hσ_ord ▸ pow_orderOf_eq_one σ
    have hpow : ∀ n (y : DL.QuatAdelic), ((galoisAdelic D σ).toMonoidHom^[n]) y = galoisAdelic D (σ ^ n) y := fun n ↦ by
      induction n with
      | zero => intro y; exact Units.ext (QuaternionAlgebra.ext (New.adeleMap_id _) (New.adeleMap_id _)
          (New.adeleMap_id _) (New.adeleMap_id _)).symm
      | succ n ih =>
        intro y; rw [Function.iterate_succ_apply', ih, pow_succ']
        exact Units.ext (QuaternionAlgebra.ext (New.adeleMap_adeleMap _ _ _)
          (New.adeleMap_adeleMap _ _ _) (New.adeleMap_adeleMap _ _ _) (New.adeleMap_adeleMap _ _ _))
    rw [hpow, hp1]
    exact Units.ext (QuaternionAlgebra.ext (New.adeleMap_id _) (New.adeleMap_id _) (New.adeleMap_id _) (New.adeleMap_id _))
  have hδ_comm_γ : δ * γ_L = γ_L * δ := by
    have hmap : ∀ n x, galoisCarrier D σ (globalTwistedNorm D σ n x) =
        x⁻¹ * globalTwistedNorm D σ n x * ((galoisCarrier D σ)^[n]) x := fun n x ↦ by
      induction n with
      | zero => rw [globalTwistedNorm.eq_def]; simp
      | succ n ih =>
        conv_lhs => rw [globalTwistedNorm.eq_def]
        conv_rhs => rw [globalTwistedNorm.eq_def]
        rw [map_mul, ih, map_mul, map_mul, map_inv, Function.iterate_succ_apply']; group
    have hnorm' : globalTwistedNorm D σ p δ = γ_L := hnorm
    have hm := hmap p δ; rw [hnorm', hgalC_base, hgalC_pow] at hm
    calc δ * γ_L = δ * (δ⁻¹ * γ_L * δ) := by rw [← hm]
      _ = γ_L * δ := by group
  have hbc_inj : Function.Injective (baseChangeAdelic D L) := fun a b hab ↦
    Units.ext (QuaternionAlgebra.ext
      (New.adeleMap_injective (algebraMap F L) (congrArg (fun z : DL.QuatAdelic ↦ z.val.re) hab))
      (New.adeleMap_injective (algebraMap F L) (congrArg (fun z : DL.QuatAdelic ↦ z.val.imI) hab))
      (New.adeleMap_injective (algebraMap F L) (congrArg (fun z : DL.QuatAdelic ↦ z.val.imJ) hab))
      (New.adeleMap_injective (algebraMap F L) (congrArg (fun z : DL.QuatAdelic ↦ z.val.imK) hab)))
  have hzpow_top : Subgroup.zpowers σ = ⊤ := Subgroup.eq_top_of_card_eq _ (by
    rw [Nat.card_zpowers, hσ_ord, IsGalois.card_aut_eq_finrank F L, hdeg])
  have hgal_desc_L : ∀ x : L, σ x = x → ∃ y : F, algebraMap F L y = x := fun x hx ↦ by
    let S : Subgroup (L ≃ₐ[F] L) :=
      { carrier := {τ | τ x = x}, one_mem' := rfl
        mul_mem' := fun ha hb ↦ by change _ = x; rw [AlgEquiv.mul_apply, hb, ha]
        inv_mem' := fun {a} ha ↦ a.injective (by change (a * a⁻¹) x = a x; rw [mul_inv_cancel, AlgEquiv.one_apply]; exact ha.symm) }
    exact IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed x).mpr fun τ ↦
      Subgroup.zpowers_le.mpr (show σ ∈ S from hx) (hzpow_top ▸ Subgroup.mem_top τ))
  have hgal_desc_A : ∀ y : New.𝔸f L, New.adeleMap (σ : L →+* L) y = y →
      ∃ x : New.𝔸f F, New.finAdeleIncl F L x = y := fun y hy ↦ by
    refine New.mem_range_finAdeleIncl_iff.mpr fun τ ↦ ?_
    let S : Subgroup (L ≃ₐ[F] L) :=
      { carrier := {g | New.adeleMap (g : L →+* L) y = y}, one_mem' := New.adeleMap_id y
        mul_mem' := fun {a b} ha hb ↦ by change New.adeleMap ((a : L →+* L).comp (b : L →+* L)) y = y; rw [← New.adeleMap_adeleMap, hb, ha]
        inv_mem' := fun {a} ha ↦ by
          calc New.adeleMap (a⁻¹ : L ≃ₐ[F] L) y = New.adeleMap a.symm.toRingHom (New.adeleMap (a : L →+* L) y) := by rw [ha]; rfl
            _ = y := New.adeleMap_ringEquiv_symm_apply_apply a.toRingEquiv y }
    exact Subgroup.zpowers_le.mpr (show σ ∈ S from hy) (hzpow_top ▸ Subgroup.mem_top τ)
  have hqm_inj : Function.Injective (quatMap (algebraMap F L) : D.Carrier → DL.Carrier) := fun u v huv ↦
    QuaternionAlgebra.ext ((algebraMap F L).injective (congrArg QuaternionAlgebra.re huv))
      ((algebraMap F L).injective (congrArg QuaternionAlgebra.imI huv))
      ((algebraMap F L).injective (congrArg QuaternionAlgebra.imJ huv))
      ((algebraMap F L).injective (congrArg QuaternionAlgebra.imK huv))
  refine ⟨?_, hbc_inj, ?_, ?_, ?_⟩
  · intro a ha b hb
    have ha' : a⁻¹ * D.diagEmb γ * a = D.diagEmb γ := (hA_F a).mp ha
    have hb' : b⁻¹ * D.diagEmb γ * b = D.diagEmb γ := (hA_F b).mp hb
    exact volumeAux_commute_adelic_of_commute_diag D γ hreg
      (by calc a * D.diagEmb γ = a * (a⁻¹ * D.diagEmb γ * a) := by rw [ha']
        _ = D.diagEmb γ * a := by group)
      (by calc b * D.diagEmb γ = b * (b⁻¹ * D.diagEmb γ * b) := by rw [hb']
        _ = D.diagEmb γ * b := by group)
  · ext t; simp only [Subgroup.mem_map, hA_F, hA_L]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha' : a⁻¹ * D.diagEmb γ * a = D.diagEmb γ := ha
      have hca : baseChangeAdelic D L a * DL.diagEmb γ_L = DL.diagEmb γ_L * baseChangeAdelic D L a := by
        rw [← hbc_diag, ← map_mul, ← map_mul]
        exact congrArg (baseChangeAdelic D L)
          (by calc a * D.diagEmb γ = a * (a⁻¹ * D.diagEmb γ * a) := by rw [ha']
            _ = D.diagEmb γ * a := by group)
      have hcomm_δ : baseChangeAdelic D L a * DL.diagEmb δ = DL.diagEmb δ * baseChangeAdelic D L a :=
        volumeAux_commute_adelic_of_commute_diag DL γ_L hreg_L hca (by rw [← map_mul, ← map_mul, hδ_comm_γ])
      change (baseChangeAdelic D L a)⁻¹ * DL.diagEmb δ * galoisAdelic D σ (baseChangeAdelic D L a) = DL.diagEmb δ
      rw [hgal_base, mul_assoc, ← hcomm_δ, ← mul_assoc, inv_mul_cancel, one_mul]
    · intro ht
      have ht' : t⁻¹ * DL.diagEmb δ * (galoisAdelic D σ).toMonoidHom t = DL.diagEmb δ := ht
      let N_A : ℕ → DL.QuatAdelic → DL.QuatAdelic := fun n x ↦ Nat.rec 1 (fun _ acc ↦ x * galoisAdelic D σ acc) n
      have hN_diag (n : ℕ) (x : DL.Carrierˣ) : N_A n (DL.diagEmb x) = DL.diagEmb (globalTwistedNorm D σ n x) := by
        induction n with
        | zero => rw [globalTwistedNorm.eq_def]; rfl
        | succ n ih =>
          conv_rhs => rw [globalTwistedNorm.eq_def]
          change DL.diagEmb x * galoisAdelic D σ (N_A n (DL.diagEmb x)) = _
          rw [ih, hgal_diag, ← map_mul]
      have ht_norm := volumeAux_twisted_norm_comm (galoisAdelic D σ).toMonoidHom N_A (fun _ ↦ rfl) (fun _ _ ↦ rfl) ht' p
      rw [hN_diag, hnorm, hgalA_pow] at ht_norm
      have ht_comm_δ : t * DL.diagEmb δ = DL.diagEmb δ * t :=
        volumeAux_commute_adelic_of_commute_diag DL γ_L hreg_L ht_norm.symm (by rw [← map_mul, ← map_mul, hδ_comm_γ])
      have ht_gal : galoisAdelic D σ t = t := by
        calc galoisAdelic D σ t
            = (galoisAdelic D σ).toMonoidHom t := rfl
          _ = (DL.diagEmb δ)⁻¹ * (t * (t⁻¹ * DL.diagEmb δ * (galoisAdelic D σ).toMonoidHom t)) := by group
          _ = (DL.diagEmb δ)⁻¹ * (t * DL.diagEmb δ) := by rw [ht']
          _ = (DL.diagEmb δ)⁻¹ * (DL.diagEmb δ * t) := by rw [ht_comm_δ]
          _ = t := by group
      let φ_ring : D.AdelicRing →+* DL.AdelicRing :=
        { toFun := fun x ↦ ⟨New.finAdeleIncl F L x.re, New.finAdeleIncl F L x.imI,
            New.finAdeleIncl F L x.imJ, New.finAdeleIncl F L x.imK⟩
          map_one' := by ext <;> simp
          map_mul' := fun x y ↦ by
            have ha : New.finAdeleIncl F L (algebraMap F (New.𝔸f F) D.a) = algebraMap L (New.𝔸f L) DL.a := by simp [DL, baseChangeQuat]
            have hb : New.finAdeleIncl F L (algebraMap F (New.𝔸f F) D.b) = algebraMap L (New.𝔸f L) DL.b := by simp [DL, baseChangeQuat]
            ext <;> simp [ha, hb]
          map_zero' := by ext <;> simp
          map_add' := fun x y ↦ by ext <;> simp }
      have hφ_inj : Function.Injective φ_ring := fun x y hxy ↦ QuaternionAlgebra.ext
        (New.adeleMap_injective (algebraMap F L) (congrArg QuaternionAlgebra.re hxy))
        (New.adeleMap_injective (algebraMap F L) (congrArg QuaternionAlgebra.imI hxy))
        (New.adeleMap_injective (algebraMap F L) (congrArg QuaternionAlgebra.imJ hxy))
        (New.adeleMap_injective (algebraMap F L) (congrArg QuaternionAlgebra.imK hxy))
      have h_in_range (z : DL.QuatAdelic) (hz : galoisAdelic D σ z = z) : z.val ∈ Set.range φ_ring := by
        obtain ⟨r0, hr0⟩ := hgal_desc_A z.val.re (congrArg (fun w : DL.QuatAdelic ↦ w.val.re) hz)
        obtain ⟨r1, hr1⟩ := hgal_desc_A z.val.imI (congrArg (fun w : DL.QuatAdelic ↦ w.val.imI) hz)
        obtain ⟨r2, hr2⟩ := hgal_desc_A z.val.imJ (congrArg (fun w : DL.QuatAdelic ↦ w.val.imJ) hz)
        obtain ⟨r3, hr3⟩ := hgal_desc_A z.val.imK (congrArg (fun w : DL.QuatAdelic ↦ w.val.imK) hz)
        exact ⟨⟨r0, r1, r2, r3⟩, QuaternionAlgebra.ext hr0 hr1 hr2 hr3⟩
      obtain ⟨a, ha⟩ := volumeAux_units_map_mem_range φ_ring hφ_inj t (h_in_range t ht_gal) (h_in_range t⁻¹ (by rw [map_inv, ht_gal]))
      have ha' : baseChangeAdelic D L a = t := Units.ext <| QuaternionAlgebra.ext
        (congrArg (fun z : DL.QuatAdelic ↦ z.val.re) ha)
        (congrArg (fun z : DL.QuatAdelic ↦ z.val.imI) ha)
        (congrArg (fun z : DL.QuatAdelic ↦ z.val.imJ) ha)
        (congrArg (fun z : DL.QuatAdelic ↦ z.val.imK) ha)
      have ht_norm' : DL.diagEmb γ_L * t = t * DL.diagEmb γ_L := ht_norm
      refine ⟨a, hbc_inj ?_, ha'⟩
      rw [map_mul, map_mul, map_inv, hbc_diag, ha']
      calc t⁻¹ * DL.diagEmb γ_L * t = t⁻¹ * (DL.diagEmb γ_L * t) := by rw [mul_assoc]
        _ = t⁻¹ * (t * DL.diagEmb γ_L) := by rw [ht_norm']
        _ = DL.diagEmb γ_L := by group
  · ext t; simp only [Subgroup.mem_map, globalTwistedCent, Subgroup.mem_mk]
    constructor
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      have hh' : h⁻¹ * γ * h = γ := hh
      have hhL_comm : ι_L h * γ_L = γ_L * ι_L h := by
        rw [← map_mul, ← map_mul]; congr 1
        calc h * γ = h * (h⁻¹ * γ * h) := by rw [hh']
          _ = γ * h := by group
      have hhL_comm_δ : ι_L h * δ = δ * ι_L h := Units.ext <| volumeAux_commute_of_commute_quat two_ne_zero
        DL.ha DL.hb hsq_L (congrArg Units.val hhL_comm) (congrArg Units.val hδ_comm_γ)
      refine ⟨ι_L h, ?_, (hbc_diag h).symm⟩
      change (ι_L h)⁻¹ * δ * galoisCarrier D σ (ι_L h) = δ
      rw [hgalC_base]
      calc (ι_L h)⁻¹ * δ * ι_L h = (ι_L h)⁻¹ * (δ * ι_L h) := by rw [mul_assoc]
        _ = (ι_L h)⁻¹ * (ι_L h * δ) := by rw [hhL_comm_δ]
        _ = δ := by group
    · rintro ⟨h', hh', rfl⟩
      have hh'' : h'⁻¹ * δ * galoisCarrier D σ h' = δ := hh'
      have hh'_norm := volumeAux_twisted_norm_comm (galoisCarrier D σ) (globalTwistedNorm D σ)
        (fun _ ↦ by rw [globalTwistedNorm.eq_def]) (fun _ _ ↦ by rw [globalTwistedNorm.eq_def]) hh'' p
      rw [hnorm, hgalC_pow] at hh'_norm
      have hh'_comm_δ : h' * δ = δ * h' := Units.ext <| volumeAux_commute_of_commute_quat two_ne_zero
        DL.ha DL.hb hsq_L (congrArg Units.val hh'_norm.symm) (congrArg Units.val hδ_comm_γ)
      have hh'_gal : galoisCarrier D σ h' = h' := by
        calc galoisCarrier D σ h' = δ⁻¹ * (h' * (h'⁻¹ * δ * galoisCarrier D σ h')) := by group
          _ = δ⁻¹ * (h' * δ) := by rw [hh'']
          _ = δ⁻¹ * (δ * h') := by rw [hh'_comm_δ]
          _ = h' := by group
      have h_in_range (z : DL.Carrierˣ) (hz : galoisCarrier D σ z = z) :
          z.val ∈ Set.range (quatMap (algebraMap F L) : D.Carrier → DL.Carrier) := by
        obtain ⟨r0, hr0⟩ := hgal_desc_L z.val.re (congrArg (fun w : DL.Carrierˣ ↦ w.val.re) hz)
        obtain ⟨r1, hr1⟩ := hgal_desc_L z.val.imI (congrArg (fun w : DL.Carrierˣ ↦ w.val.imI) hz)
        obtain ⟨r2, hr2⟩ := hgal_desc_L z.val.imJ (congrArg (fun w : DL.Carrierˣ ↦ w.val.imJ) hz)
        obtain ⟨r3, hr3⟩ := hgal_desc_L z.val.imK (congrArg (fun w : DL.Carrierˣ ↦ w.val.imK) hz)
        exact ⟨⟨r0, r1, r2, r3⟩, QuaternionAlgebra.ext hr0 hr1 hr2 hr3⟩
      obtain ⟨h, hιh⟩ := volumeAux_units_map_mem_range (quatMap (algebraMap F L)) hqm_inj h'
        (h_in_range h' hh'_gal) (h_in_range h'⁻¹ (by rw [map_inv, hh'_gal]))
      have hιh' : ι_L h = h' := hιh
      have hdiag_eq : baseChangeAdelic D L (D.diagEmb h) = DL.diagEmb h' := by
        rw [hbc_diag, hιh']
      refine ⟨D.diagEmb h, ⟨h, (Units.map_injective hqm_inj) ?_, rfl⟩, hdiag_eq⟩
      change ι_L (h⁻¹ * γ * h) = ι_L γ
      have hh'_norm' : γ_L * h' = h' * γ_L := hh'_norm
      rw [map_mul, map_mul, map_inv, hιh']
      calc h'⁻¹ * γ_L * h' = h'⁻¹ * (γ_L * h') := by rw [mul_assoc]
        _ = h'⁻¹ * (h' * γ_L) := by rw [hh'_norm']
        _ = γ_L := by group
  · ext t; simp only [Subgroup.mem_map, Subgroup.mem_inf, quatCenterSubgroup, globalTwistedCent, Subgroup.mem_mk]
    constructor
    · rintro ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, rfl⟩
      let a_L : Lˣ := Units.map (algebraMap F L).toMonoidHom a
      have ha_eq : ι_L (Units.map (algebraMap F D.Carrier).toMonoidHom a) = Units.map (algebraMap L DL.Carrier).toMonoidHom a_L := by
        have hm : (algebraMap F D.Carrier a.val) = ⟨a.val, 0, 0, 0⟩ := by ext <;> simp [Algebra.algebraMap_eq_smul_one]
        have hmL : (algebraMap L DL.Carrier a_L.val) = ⟨a_L.val, 0, 0, 0⟩ := by ext <;> simp [Algebra.algebraMap_eq_smul_one]
        refine Units.ext ?_
        change quatMap (algebraMap F L) (algebraMap F D.Carrier a.val) = algebraMap L DL.Carrier a_L.val
        rw [hm, hmL]
        exact QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _)
      have hgal : galoisCarrier D σ (Units.map (algebraMap L DL.Carrier).toMonoidHom a_L) =
          Units.map (algebraMap L DL.Carrier).toMonoidHom a_L := Units.ext <|
        QuaternionAlgebra.ext (σ.commutes _) (by simp [galoisCarrier]) (by simp [galoisCarrier]) (by simp [galoisCarrier])
      have hcomm : Units.map (algebraMap L DL.Carrier).toMonoidHom a_L * δ =
          δ * Units.map (algebraMap L DL.Carrier).toMonoidHom a_L := Units.ext (Algebra.commutes a_L.val δ.val)
      refine ⟨Units.map (algebraMap L DL.Carrier).toMonoidHom a_L, ⟨?_, ⟨a_L, rfl⟩⟩, by rw [hbc_diag, ha_eq]⟩
      change (Units.map (algebraMap L DL.Carrier).toMonoidHom a_L)⁻¹ * δ *
          galoisCarrier D σ (Units.map (algebraMap L DL.Carrier).toMonoidHom a_L) = δ
      rw [hgal, mul_assoc, ← hcomm, ← mul_assoc, inv_mul_cancel, one_mul]
    · rintro ⟨_, ⟨hz'_cent, ⟨b, rfl⟩⟩, rfl⟩
      have hcomm : Units.map (algebraMap L DL.Carrier).toMonoidHom b * δ =
          δ * Units.map (algebraMap L DL.Carrier).toMonoidHom b := Units.ext (Algebra.commutes b.val δ.val)
      have hz' : (Units.map (algebraMap L DL.Carrier).toMonoidHom b)⁻¹ * δ *
          galoisCarrier D σ (Units.map (algebraMap L DL.Carrier).toMonoidHom b) = δ := hz'_cent
      have hgal : galoisCarrier D σ (Units.map (algebraMap L DL.Carrier).toMonoidHom b) =
          Units.map (algebraMap L DL.Carrier).toMonoidHom b := by
        calc galoisCarrier D σ (Units.map (algebraMap L DL.Carrier).toMonoidHom b)
            = δ⁻¹ * (Units.map (algebraMap L DL.Carrier).toMonoidHom b *
                ((Units.map (algebraMap L DL.Carrier).toMonoidHom b)⁻¹ * δ *
                  galoisCarrier D σ (Units.map (algebraMap L DL.Carrier).toMonoidHom b))) := by group
          _ = δ⁻¹ * (Units.map (algebraMap L DL.Carrier).toMonoidHom b * δ) := by rw [hz']
          _ = δ⁻¹ * (δ * Units.map (algebraMap L DL.Carrier).toMonoidHom b) := by rw [hcomm]
          _ = Units.map (algebraMap L DL.Carrier).toMonoidHom b := by group
      have hb_σ : σ b.val = b.val := by simpa [galoisCarrier] using congrArg (fun z : DL.Carrierˣ ↦ z.val.re) hgal
      obtain ⟨a, ha⟩ := volumeAux_units_map_mem_range (algebraMap F L) (algebraMap F L).injective b
        (hgal_desc_L b.val hb_σ) (hgal_desc_L (b⁻¹).val (by rw [Units.val_inv_eq_inv_val, map_inv₀, hb_σ]))
      have ha_eq : ι_L (Units.map (algebraMap F D.Carrier).toMonoidHom a) = Units.map (algebraMap L DL.Carrier).toMonoidHom b := by
        have hm : (algebraMap F D.Carrier a.val) = ⟨a.val, 0, 0, 0⟩ := by ext <;> simp [Algebra.algebraMap_eq_smul_one]
        have hmL : (algebraMap L DL.Carrier b.val) = ⟨b.val, 0, 0, 0⟩ := by ext <;> simp [Algebra.algebraMap_eq_smul_one]
        refine Units.ext ?_
        change quatMap (algebraMap F L) (algebraMap F D.Carrier a.val) = algebraMap L DL.Carrier b.val
        rw [hm, hmL]
        exact QuaternionAlgebra.ext (congrArg Units.val ha) (map_zero _) (map_zero _) (map_zero _)
      exact ⟨D.diagEmb (Units.map (algebraMap F D.Carrier).toMonoidHom a),
        ⟨Units.map (algebraMap F D.Carrier).toMonoidHom a, ⟨a, rfl⟩, rfl⟩, by rw [hbc_diag, ha_eq]⟩

end OrbitalVolumeAux4
end Lib.HilbertGalois.BaseChange
