module

public import Lib.HilbertGalois.BaseChange.QuatOrbitalRegrouping
public import Lib.HilbertGalois.BaseChange.QuatOrbitalTraceFormula
import Lib.HilbertGalois.BaseChange.QuatOrbitalClassMatchingAux1

/-!
# Orbital term invariance and support finiteness helpers for `QuatOrbitalClassMatching`
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section ClassMatchingAux2

def classMatchingAux_orbTerm {E : Type} [Field E] [NumberField E] (D : QuatAlg E)
    (K : Subgroup D.QuatAdelic) (τ : D.QuatAdelic ≃* D.QuatAdelic)
    (τ_D : D.Carrierˣ →* D.Carrierˣ) (Φ : D.QuatAdelic → ℂ) (w : D.Carrierˣ → ℂ) (δ : D.Carrierˣ) : ℂ :=
  let ZK : Subgroup D.QuatAdelic := D.scalarAdelic.range ⊔ K
  let H_δ : Subgroup D.QuatAdelic := (globalTwistedCent D τ_D δ).map D.diagEmb
  let Z_δ : Subgroup D.QuatAdelic := (globalTwistedCent D τ_D δ ⊓ quatCenterSubgroup D).map D.diagEmb
  w δ * ∑ᶠ x : DoubleCoset.Quotient (H_δ : Set D.QuatAdelic) (ZK : Set D.QuatAdelic),
    ((Z_δ.relIndex (H_δ ⊓ (ConjAct.toConjAct x.out • ZK)) : ℂ)⁻¹) * Φ (x.out⁻¹ * D.diagEmb δ * τ x.out)

lemma classMatchingAux_orbTerm_congr {E : Type} [Field E] [NumberField E] (D : QuatAlg E)
    (K : Subgroup D.QuatAdelic) (τ : D.QuatAdelic ≃* D.QuatAdelic)
    (τ_D : D.Carrierˣ →* D.Carrierˣ) (hτ_diag : ∀ γ, τ (D.diagEmb γ) = D.diagEmb (τ_D γ))
    (Φ : D.QuatAdelic → ℂ) (w : D.Carrierˣ → ℂ)
    (hΦ_ZK : ∀ k ∈ D.scalarAdelic.range ⊔ K, ∀ g, Φ (k⁻¹ * g * τ k) = Φ g)
    (hΦ_center : ∀ z ∈ quatCenterSubgroup D, ∀ δ g, Φ (D.diagEmb z * g) * w (z * δ) = Φ g * w δ)
    (hw_conj : ∀ h δ, w (h⁻¹ * δ * τ_D h) = w δ) {δ₁ δ₂ : D.Carrierˣ}
    (hrel : Quotient.mk (twistedConjSetoid D τ_D) (QuotientGroup.mk δ₁) =
      Quotient.mk (twistedConjSetoid D τ_D) (QuotientGroup.mk δ₂)) :
    classMatchingAux_orbTerm D K τ τ_D Φ w δ₁ = classMatchingAux_orbTerm D K τ τ_D Φ w δ₂ := by
  have hcenter_comm (z : D.Carrierˣ) (hz : z ∈ quatCenterSubgroup D) :
      (∀ u : D.Carrierˣ, z * u = u * z) ∧ (∀ g : D.QuatAdelic, D.diagEmb z * g = g * D.diagEmb z) := by
    rcases hz with ⟨a, rfl⟩
    refine ⟨fun u ↦ Units.ext (Algebra.commutes a.val u.val), fun g ↦ ?_⟩
    rw [classMatchingAux_diagEmb_scalar]
    exact Units.ext (Algebra.commutes (New.principalIdele a).val g.val)
  have hT_z (z : D.Carrierˣ) (hz : z ∈ quatCenterSubgroup D) (δ : D.Carrierˣ) :
      classMatchingAux_orbTerm D K τ τ_D Φ w (z * δ) = classMatchingAux_orbTerm D K τ τ_D Φ w δ := by
    have hcent_eq : globalTwistedCent D τ_D (z * δ) = globalTwistedCent D τ_D δ := by
      ext h; change h⁻¹ * (z * δ) * τ_D h = z * δ ↔ h⁻¹ * δ * τ_D h = δ
      rw [← mul_assoc h⁻¹ z δ, ← (hcenter_comm z hz).1 h⁻¹]; simp only [mul_assoc, mul_left_cancel_iff]
    let ZK : Subgroup D.QuatAdelic := D.scalarAdelic.range ⊔ K
    suffices ∀ (H' : Subgroup D.Carrierˣ), H' = globalTwistedCent D τ_D δ →
        w (z * δ) * ∑ᶠ x : DoubleCoset.Quotient ((H'.map D.diagEmb : Subgroup D.QuatAdelic) : Set D.QuatAdelic) ZK,
          (((H' ⊓ quatCenterSubgroup D).map D.diagEmb).relIndex (H'.map D.diagEmb ⊓ (ConjAct.toConjAct x.out • ZK)) : ℂ)⁻¹ *
            Φ (x.out⁻¹ * D.diagEmb (z * δ) * τ x.out) =
        w δ * ∑ᶠ x : DoubleCoset.Quotient (((globalTwistedCent D τ_D δ).map D.diagEmb : Subgroup D.QuatAdelic) : Set D.QuatAdelic) ZK,
          (((globalTwistedCent D τ_D δ ⊓ quatCenterSubgroup D).map D.diagEmb).relIndex
            ((globalTwistedCent D τ_D δ).map D.diagEmb ⊓ (ConjAct.toConjAct x.out • ZK)) : ℂ)⁻¹ *
            Φ (x.out⁻¹ * D.diagEmb δ * τ x.out) from
      this (globalTwistedCent D τ_D (z * δ)) hcent_eq
    rintro H' rfl; simp_rw [classMatchingAux_mul_finsum_complex]; refine finsum_congr fun x ↦ ?_
    have hΦ_eq : Φ (x.out⁻¹ * D.diagEmb (z * δ) * τ x.out) * w (z * δ) =
        Φ (x.out⁻¹ * D.diagEmb δ * τ x.out) * w δ := by
      have hz1 : x.out⁻¹ * D.diagEmb (z * δ) = D.diagEmb z * (x.out⁻¹ * D.diagEmb δ) := by
        rw [map_mul, ← mul_assoc, ← (hcenter_comm z hz).2 _, mul_assoc]
      rw [hz1, mul_assoc (D.diagEmb z)]
      exact hΦ_center z hz δ _
    calc w (z * δ) *
          ((((globalTwistedCent D τ_D δ ⊓ quatCenterSubgroup D).map D.diagEmb).relIndex
              ((globalTwistedCent D τ_D δ).map D.diagEmb ⊓ (ConjAct.toConjAct x.out • ZK)) : ℂ)⁻¹ *
            Φ (x.out⁻¹ * D.diagEmb (z * δ) * τ x.out))
        = (((globalTwistedCent D τ_D δ ⊓ quatCenterSubgroup D).map D.diagEmb).relIndex
              ((globalTwistedCent D τ_D δ).map D.diagEmb ⊓ (ConjAct.toConjAct x.out • ZK)) : ℂ)⁻¹ *
            (Φ (x.out⁻¹ * D.diagEmb (z * δ) * τ x.out) * w (z * δ)) := by ring
      _ = (((globalTwistedCent D τ_D δ ⊓ quatCenterSubgroup D).map D.diagEmb).relIndex
              ((globalTwistedCent D τ_D δ).map D.diagEmb ⊓ (ConjAct.toConjAct x.out • ZK)) : ℂ)⁻¹ *
            (Φ (x.out⁻¹ * D.diagEmb δ * τ x.out) * w δ) := by rw [hΦ_eq]
      _ = _ := by ring
  have hT_conj (h δ : D.Carrierˣ) :
      classMatchingAux_orbTerm D K τ τ_D Φ w (h⁻¹ * δ * τ_D h) = classMatchingAux_orbTerm D K τ τ_D Φ w δ := by
    let δ' := h⁻¹ * δ * τ_D h; let ZK : Subgroup D.QuatAdelic := D.scalarAdelic.range ⊔ K
    let H₁ := (globalTwistedCent D τ_D δ').map D.diagEmb
    let H₂ := (globalTwistedCent D τ_D δ).map D.diagEmb
    let Z₁ := (globalTwistedCent D τ_D δ' ⊓ quatCenterSubgroup D).map D.diagEmb
    let Z₂ := (globalTwistedCent D τ_D δ ⊓ quatCenterSubgroup D).map D.diagEmb
    have hH_mem (u : D.Carrierˣ) : h * u * h⁻¹ ∈ globalTwistedCent D τ_D δ ↔ u ∈ globalTwistedCent D τ_D δ' := by
      change (h * u * h⁻¹)⁻¹ * δ * τ_D (h * u * h⁻¹) = δ ↔ u⁻¹ * (h⁻¹ * δ * τ_D h) * τ_D u = h⁻¹ * δ * τ_D h
      simp only [mul_inv_rev, inv_inv, map_mul, map_inv]
      refine ⟨fun hu ↦ by calc u⁻¹ * (h⁻¹ * δ * τ_D h) * τ_D u
            = h⁻¹ * (h * (u⁻¹ * h⁻¹) * δ * (τ_D h * τ_D u * (τ_D h)⁻¹)) * τ_D h := by group
          _ = _ := by rw [hu],
        fun hu ↦ by calc h * (u⁻¹ * h⁻¹) * δ * (τ_D h * τ_D u * (τ_D h)⁻¹)
            = h * (u⁻¹ * (h⁻¹ * δ * τ_D h) * τ_D u) * (τ_D h)⁻¹ := by group
          _ = h * (h⁻¹ * δ * τ_D h) * (τ_D h)⁻¹ := by rw [hu]
          _ = δ := by group⟩
    have hZ_eq : Z₁ = Z₂ := by
      ext y; simp only [Z₁, Z₂, Subgroup.mem_map, Subgroup.mem_inf]
      refine ⟨fun ⟨u, ⟨hu, huz⟩, hy⟩ ↦ ⟨u, ⟨?_, huz⟩, hy⟩, fun ⟨u, ⟨hu, huz⟩, hy⟩ ↦ ⟨u, ⟨?_, huz⟩, hy⟩⟩
      · rwa [← hH_mem u, show h * u * h⁻¹ = u by rw [← (hcenter_comm u huz).1 h]; group] at hu
      · rw [← hH_mem u, show h * u * h⁻¹ = u by rw [← (hcenter_comm u huz).1 h]; group]; exact hu
    let e : DoubleCoset.Quotient (H₁ : Set D.QuatAdelic) (ZK : Set D.QuatAdelic) ≃
        DoubleCoset.Quotient (H₂ : Set D.QuatAdelic) (ZK : Set D.QuatAdelic) :=
      { toFun := Quotient.lift (fun x ↦ DoubleCoset.mk H₂ ZK (D.diagEmb h * x)) fun x y hxy ↦
          DoubleCoset.eq.mpr <| by
            obtain ⟨_, ⟨u, hu, rfl⟩, k, hk, rfl⟩ := DoubleCoset.rel_iff.mp hxy
            exact ⟨_, ⟨h * u * h⁻¹, (hH_mem u).mpr hu, rfl⟩, k, hk, by simp only [map_mul, map_inv]; group⟩
        invFun := Quotient.lift (fun y ↦ DoubleCoset.mk H₁ ZK ((D.diagEmb h)⁻¹ * y)) fun x y hxy ↦
          DoubleCoset.eq.mpr <| by
            obtain ⟨_, ⟨u, hu, rfl⟩, k, hk, rfl⟩ := DoubleCoset.rel_iff.mp hxy
            exact ⟨_, ⟨h⁻¹ * u * h, (hH_mem _).mp (by simpa [mul_assoc] using hu), rfl⟩, k, hk,
              by simp only [map_mul, map_inv]; group⟩
        left_inv := fun q ↦ Quotient.inductionOn q fun x ↦ DoubleCoset.eq.mpr ⟨1, H₁.one_mem, 1, ZK.one_mem, by group⟩
        right_inv := fun q ↦ Quotient.inductionOn q fun y ↦ DoubleCoset.eq.mpr ⟨1, H₂.one_mem, 1, ZK.one_mem, by group⟩ }
    dsimp only [classMatchingAux_orbTerm]; rw [hw_conj h δ]
    refine congrArg (w δ * ·) ((finsum_congr fun x ↦ ?_).trans (finsum_comp_equiv e))
    have hx_eq : DoubleCoset.mk H₂ ZK (D.diagEmb h * x.out) = DoubleCoset.mk H₂ ZK (e x).out := by
      have : e x = DoubleCoset.mk H₂ ZK (D.diagEmb h * x.out) := by
        conv_lhs => rw [← DoubleCoset.out_eq' x]
        rfl
      rw [this, DoubleCoset.out_eq']
    obtain ⟨_, ⟨a, ha, rfl⟩, k, hk, hxk⟩ := DoubleCoset.eq.mp hx_eq
    have hΦ_eq : Φ ((e x).out⁻¹ * D.diagEmb δ * τ (e x).out) = Φ (x.out⁻¹ * D.diagEmb δ' * τ x.out) := by
      have hsub : (e x).out⁻¹ * D.diagEmb δ * τ (e x).out = k⁻¹ * (x.out⁻¹ * D.diagEmb δ' * τ x.out) * τ k := by
        rw [hxk]; simp only [mul_inv_rev, map_mul, hτ_diag]
        have ha' : D.diagEmb a⁻¹ * D.diagEmb δ * D.diagEmb (τ_D a) = D.diagEmb δ := by
          rw [← map_mul, ← map_mul, (ha : a⁻¹ * δ * τ_D a = δ)]
        have hδ' : D.diagEmb h⁻¹ * D.diagEmb δ * D.diagEmb (τ_D h) = D.diagEmb δ' := by
          rw [← map_mul, ← map_mul]
        rw [← hδ']; calc k⁻¹ * (x.out⁻¹ * (D.diagEmb h)⁻¹ * (D.diagEmb a)⁻¹) * D.diagEmb δ *
            (D.diagEmb (τ_D a) * (D.diagEmb (τ_D h) * τ x.out) * τ k)
            = k⁻¹ * (x.out⁻¹ * (D.diagEmb h)⁻¹ * (D.diagEmb a⁻¹ * D.diagEmb δ * D.diagEmb (τ_D a)) *
              D.diagEmb (τ_D h) * τ x.out) * τ k := by simp only [map_inv]; group
          _ = k⁻¹ * (x.out⁻¹ * (D.diagEmb h⁻¹ * D.diagEmb δ * D.diagEmb (τ_D h)) * τ x.out) * τ k := by
              rw [ha']; simp only [map_inv]; group
      rw [hsub]; exact hΦ_ZK k hk _
    let g := D.diagEmb a * D.diagEmb h
    have hidx : Z₁.relIndex (H₁ ⊓ (ConjAct.toConjAct x.out • ZK)) =
        Z₂.relIndex (H₂ ⊓ (ConjAct.toConjAct (e x).out • ZK)) := by
      let c_g := (MulAut.conj g).toMonoidHom
      have hcH : H₂.comap c_g = H₁ := by
        ext y; change g * y * g⁻¹ ∈ H₂ ↔ y ∈ H₁
        have ha_mem : D.diagEmb a ∈ H₂ := ⟨a, ha, rfl⟩
        have hconj_a : g * y * g⁻¹ ∈ H₂ ↔ D.diagEmb h * y * (D.diagEmb h)⁻¹ ∈ H₂ := by
          rw [show g * y * g⁻¹ = D.diagEmb a * (D.diagEmb h * y * (D.diagEmb h)⁻¹) * (D.diagEmb a)⁻¹ by
            simp only [g]; group]
          exact ⟨fun hy ↦ by simpa [mul_assoc] using H₂.mul_mem (H₂.mul_mem (H₂.inv_mem ha_mem) hy) ha_mem,
            fun hy ↦ H₂.mul_mem (H₂.mul_mem ha_mem hy) (H₂.inv_mem ha_mem)⟩
        rw [hconj_a]; simp only [H₁, H₂, Subgroup.mem_map]
        exact ⟨fun ⟨u, hu, hu_eq⟩ ↦ ⟨h⁻¹ * u * h, (hH_mem _).mp (by simpa [mul_assoc] using hu),
            by simp only [map_mul, map_inv]; rw [hu_eq]; group⟩,
          fun ⟨u, hu, hu_eq⟩ ↦ ⟨h * u * h⁻¹, (hH_mem u).mpr hu,
            by simp only [map_mul, map_inv]; rw [hu_eq]⟩⟩
      have hcZ : Z₂.comap c_g = Z₁ := by
        ext y; change g * y * g⁻¹ ∈ Z₂ ↔ y ∈ Z₁
        rw [← hZ_eq]; simp only [Z₁, Subgroup.mem_map, Subgroup.mem_inf]
        refine ⟨fun ⟨u, ⟨hu, huz⟩, hu_eq⟩ ↦ ?_, fun ⟨u, ⟨hu, huz⟩, hu_eq⟩ ↦ ⟨u, ⟨hu, huz⟩, ?_⟩⟩
        · have hyu : D.diagEmb u = y := by
            calc D.diagEmb u = g⁻¹ * (g * D.diagEmb u) := by group
              _ = g⁻¹ * (D.diagEmb u * g) := by rw [(hcenter_comm u huz).2 g]
              _ = g⁻¹ * ((g * y * g⁻¹) * g) := by rw [hu_eq]
              _ = y := by group
          exact ⟨u, ⟨hu, huz⟩, hyu⟩
        · calc D.diagEmb u = (D.diagEmb u * g) * g⁻¹ := by group
            _ = (g * D.diagEmb u) * g⁻¹ := by rw [(hcenter_comm u huz).2 g]
            _ = g * y * g⁻¹ := by rw [hu_eq]
      have hcZK : (ConjAct.toConjAct (e x).out • ZK).comap c_g = ConjAct.toConjAct x.out • ZK := by
        ext y; change g * y * g⁻¹ ∈ ConjAct.toConjAct (e x).out • ZK ↔ y ∈ ConjAct.toConjAct x.out • ZK
        simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, map_inv,
          ConjAct.ofConjAct_toConjAct]
        have hcg_eq : ((e x).out)⁻¹ * (g * y * g⁻¹) * ((e x).out⁻¹)⁻¹ = k⁻¹ * (x.out⁻¹ * y * (x.out⁻¹)⁻¹) * k := by
          rw [hxk]; simp only [g]; group
        rw [hcg_eq]
        exact ⟨fun hy ↦ by simpa [mul_assoc] using ZK.mul_mem (ZK.mul_mem hk hy) (ZK.inv_mem hk),
          fun hy ↦ ZK.mul_mem (ZK.mul_mem (ZK.inv_mem hk) hy) hk⟩
      rw [← Subgroup.map_comap_eq_self_of_surjective (show Function.Surjective c_g from (MulAut.conj g).surjective)
          (H₂ ⊓ (ConjAct.toConjAct (e x).out • ZK)),
        ← Subgroup.relIndex_comap, Subgroup.comap_inf, hcH, hcZK, hcZ]
    rw [hΦ_eq, hidx]
  obtain ⟨h, hh⟩ := Quotient.exact hrel
  have hz₁ : (QuotientGroup.mk (s := quatCenterSubgroup D) δ₁).out⁻¹ * δ₁ ∈ quatCenterSubgroup D :=
    QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk (s := quatCenterSubgroup D) δ₁))
  have hz₂ : (h⁻¹ * (QuotientGroup.mk (s := quatCenterSubgroup D) δ₁).out * τ_D h)⁻¹ * δ₂ ∈ quatCenterSubgroup D :=
    QuotientGroup.eq.mp hh
  have h1 : δ₁ = ((QuotientGroup.mk (s := quatCenterSubgroup D) δ₁).out⁻¹ * δ₁) *
      (QuotientGroup.mk (s := quatCenterSubgroup D) δ₁).out := by rw [(hcenter_comm _ hz₁).1]; group
  have h2 : δ₂ = ((h⁻¹ * (QuotientGroup.mk (s := quatCenterSubgroup D) δ₁).out * τ_D h)⁻¹ * δ₂) *
      (h⁻¹ * (QuotientGroup.mk (s := quatCenterSubgroup D) δ₁).out * τ_D h) := by rw [(hcenter_comm _ hz₂).1]; group
  conv_lhs => rw [h1, hT_z _ hz₁]
  conv_rhs => rw [h2, hT_z _ hz₂, hT_conj]

lemma classMatchingAux_coset_supp {E : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
    (D : QuatAlg E) (hD : D.IsDefiniteQuat)
    (𝒪 : D.QuatOrder) (K : Subgroup D.QuatAdelic) (hK_le : K ≤ D.adelicOrderUnits 𝒪)
    (χ : (New.𝔸f E)ˣ →* ℂˣ) (a : MonoidAlgebra ℂ D.QuatAdelic) (r₁ r₂ : D.QuatAdelic) :
    {q : D.Carrierˣ ⧸ quatCenterSubgroup D |
      quatCentralTestFn D K χ a (r₁⁻¹ * D.diagEmb q.out * r₂) ≠ 0}.Finite := by
  classical
  refine ((New.Variety.cosetFn K a).support.finite_toSet.biUnion fun q₀ _ ↦
    finite_class_coset_mod_center D hD 𝒪 K hK_le r₁ r₂ q₀.out).subset fun q hq ↦ ?_
  simp only [Set.mem_ofPred_eq, quatCentralTestFn] at hq
  obtain ⟨q₀, hq₀⟩ := classMatchingAux_finsum_exists_ne_zero _ hq
  simp only [ne_eq, mul_eq_zero, not_or] at hq₀
  split_ifs at hq₀ with hex
  · obtain ⟨z, hz⟩ := hex
    let k := ((D.scalarAdelic z)⁻¹ * (r₁⁻¹ * D.diagEmb q.out * r₂))⁻¹ * q₀.out
    have hk : k ∈ K := QuotientGroup.eq.mp (hz.trans (QuotientGroup.out_eq' q₀).symm)
    refine Set.mem_biUnion (Finsupp.mem_support_iff.mpr hq₀.1)
      ⟨D.scalarAdelic z * q₀.out, ⟨D.scalarAdelic z, ⟨z, rfl⟩, q₀.out, rfl, rfl⟩,
        k⁻¹, K.inv_mem hk, ?_⟩
    dsimp only [k]; group
  · exact absurd rfl hq₀.2

lemma classMatchingAux_supp_orb {E : Type} [Field E] [NumberField E] (D : QuatAlg E)
    (K : Subgroup D.QuatAdelic) (τ : D.QuatAdelic ≃* D.QuatAdelic)
    (τ_D : D.Carrierˣ →* D.Carrierˣ) (hτ_diag : ∀ γ, τ (D.diagEmb γ) = D.diagEmb (τ_D γ))
    (Φ : D.QuatAdelic → ℂ) (w : D.Carrierˣ → ℂ)
    (hΦ_ZK : ∀ k ∈ D.scalarAdelic.range ⊔ K, ∀ g, Φ (k⁻¹ * g * τ k) = Φ g)
    (hΦ_center : ∀ z ∈ quatCenterSubgroup D, ∀ δ g, Φ (D.diagEmb z * g) * w (z * δ) = Φ g * w δ)
    (hw_conj : ∀ h δ, w (h⁻¹ * δ * τ_D h) = w δ)
    (hQ_fin : Finite (DoubleCoset.Quotient (D.diagEmb.range : Set D.QuatAdelic)
      ((D.scalarAdelic.range ⊔ K : Subgroup _) : Set _)))
    (hΦ_fin : ∀ c : DoubleCoset.Quotient (D.diagEmb.range : Set D.QuatAdelic)
      ((D.scalarAdelic.range ⊔ K : Subgroup _) : Set _),
      {q : D.Carrierˣ ⧸ quatCenterSubgroup D | Φ (c.out⁻¹ * D.diagEmb q.out * τ c.out) ≠ 0}.Finite) :
    {cl : Quotient (twistedConjSetoid D τ_D) |
      classMatchingAux_orbTerm D K τ τ_D Φ w cl.out.out ≠ 0}.Finite := by
  let : Fintype (DoubleCoset.Quotient (D.diagEmb.range : Set D.QuatAdelic)
      ((D.scalarAdelic.range ⊔ K : Subgroup _) : Set _)) := Fintype.ofFinite _
  refine (Set.finite_iUnion fun c ↦ (hΦ_fin c).image (Quotient.mk (twistedConjSetoid D τ_D))).subset fun cl hcl ↦ ?_
  dsimp only [Set.mem_ofPred_eq, classMatchingAux_orbTerm] at hcl
  have hmul := mul_ne_zero_iff.mp hcl
  obtain ⟨x, hx⟩ := classMatchingAux_finsum_exists_ne_zero _ hmul.2
  have hΦx : Φ (x.out⁻¹ * D.diagEmb cl.out.out * τ x.out) ≠ 0 := right_ne_zero_of_mul hx
  let c := DoubleCoset.mk D.diagEmb.range (D.scalarAdelic.range ⊔ K : Subgroup _) x.out
  obtain ⟨_, ⟨h, rfl⟩, k, hk, hxk⟩ := DoubleCoset.eq.mp (DoubleCoset.out_eq' c)
  have hΦc : Φ (c.out⁻¹ * D.diagEmb (h⁻¹ * cl.out.out * (τ_D h⁻¹)⁻¹) * τ c.out) ≠ 0 := by
    have harg : c.out⁻¹ * D.diagEmb (h⁻¹ * cl.out.out * (τ_D h⁻¹)⁻¹) * τ c.out =
        (k⁻¹)⁻¹ * (x.out⁻¹ * D.diagEmb cl.out.out * τ x.out) * τ k⁻¹ := by
      rw [show c.out = D.diagEmb h⁻¹ * x.out * k⁻¹ by rw [hxk, map_inv]; group]
      simp only [mul_inv_rev, inv_inv, map_mul, map_inv, hτ_diag]; group
    rw [harg, hΦ_ZK k⁻¹ (Subgroup.inv_mem _ (SetLike.mem_coe.mp hk)) _]; exact hΦx
  let q : D.Carrierˣ ⧸ quatCenterSubgroup D := QuotientGroup.mk (h⁻¹ * cl.out.out * (τ_D h⁻¹)⁻¹)
  have hmem_z : q.out⁻¹ * (h⁻¹ * cl.out.out * (τ_D h⁻¹)⁻¹) ∈ quatCenterSubgroup D :=
    QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
  obtain ⟨a, ha⟩ := hmem_z
  let z := q.out⁻¹ * (h⁻¹ * cl.out.out * (τ_D h⁻¹)⁻¹)
  have hcomm : z * q.out = q.out * z := by
    have hza : z = Units.map (algebraMap E D.Carrier).toMonoidHom a := ha.symm
    rw [hza]; exact Units.ext (Algebra.commutes a.val q.out.val)
  have hqz : h⁻¹ * cl.out.out * (τ_D h⁻¹)⁻¹ = z * q.out := by rw [hcomm]; dsimp [z]; group
  have hwc : w (z * q.out) ≠ 0 := by
    rw [← hqz, map_inv, inv_inv, hw_conj h cl.out.out]; exact hmul.1
  have hΦq : Φ (c.out⁻¹ * D.diagEmb q.out * τ c.out) ≠ 0 := fun h0 ↦ by
    have heq := hΦ_center z ⟨a, ha⟩ q.out (c.out⁻¹ * D.diagEmb q.out * τ c.out)
    have harg : D.diagEmb z * (c.out⁻¹ * D.diagEmb q.out * τ c.out) =
        c.out⁻¹ * D.diagEmb (z * q.out) * τ c.out := by
      have hcz : D.diagEmb z * c.out⁻¹ = c.out⁻¹ * D.diagEmb z := by
        have hza : z = Units.map (algebraMap E D.Carrier).toMonoidHom a := ha.symm
        rw [hza, classMatchingAux_diagEmb_scalar]; exact Units.ext (Algebra.commutes _ _)
      rw [map_mul D.diagEmb z q.out, ← mul_assoc c.out⁻¹, ← hcz]; group
    rw [h0, zero_mul, harg, ← hqz] at heq
    exact mul_ne_zero hΦc (by rwa [hqz]) heq
  refine Set.mem_iUnion.mpr ⟨c, q, hΦq, ?_⟩
  have hmk_rel : Quotient.mk (twistedConjSetoid D τ_D) cl.out =
      Quotient.mk (twistedConjSetoid D τ_D) q :=
    Quotient.sound ⟨h, by simp [q]⟩
  exact hmk_rel.symm.trans (Quotient.out_eq' cl)

end ClassMatchingAux2
end Lib.HilbertGalois.BaseChange
