module

public import Lib.HilbertGalois.BaseChange.QuatOrbitalStab
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Auxiliary twisted-stabilizer and regrouping lemmas
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section RegroupingAux
variable {F L : Type} [Field F] [NumberField F]

omit [NumberField F] in
private lemma twistedConj_mk_eq_aux (D : QuatAlg F) {x y a b : D.Carrierˣ}
    (h : x⁻¹ * y ∈ quatCenterSubgroup D) :
    (QuotientGroup.mk (a * y * b) : D.Carrierˣ ⧸ quatCenterSubgroup D) =
      QuotientGroup.mk (a * x * b) := by
  rcases h with ⟨z, hz⟩
  set c := Units.map (algebraMap F D.Carrier).toMonoidHom z
  have hy : y = x * c := by rw [hz]; group
  have hc : c * b = b * c := Units.ext (Algebra.commutes z.val b.val)
  rw [hy, ← mul_assoc a, mul_assoc (a * x), hc, ← mul_assoc]
  exact QuotientGroup.mk_mul_of_mem _ ⟨z, rfl⟩

private lemma re_conj_quat {K : Type*} [CommRing K] {a b : K} (u x : (ℍ[K, a, b])ˣ) :
    ((u⁻¹ * x * u : (ℍ[K, a, b])ˣ) : ℍ[K, a, b]).re = x.val.re := by
  have hmul_re (y z : ℍ[K, a, b]) : (y * z).re = (z * y).re := by
    rcases y with ⟨_, _, _, _⟩; rcases z with ⟨_, _, _, _⟩; simp; ring
  change ((u⁻¹ : (ℍ[K, a, b])ˣ).val * x.val * u.val).re = x.val.re
  rw [hmul_re, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

omit [NumberField F] in
private lemma galoisCarrier_iterate_orderOf [Field L] [NumberField L] [Algebra F L]
    (D : QuatAlg F) (σ : L ≃ₐ[F] L) {p : ℕ} (hσ_ord : orderOf σ = p)
    (x : (baseChangeQuat D L).Carrierˣ) : (galoisCarrier D σ)^[p] x = x := by
  have hiter (n : ℕ) (y : (baseChangeQuat D L).Carrierˣ) :
      (galoisCarrier D σ)^[n] y = galoisCarrier D (σ ^ n) y := by
    induction n generalizing y with
    | zero => rw [Function.iterate_zero, id_eq, pow_zero]; ext <;> rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ']; ext <;> rfl
  rw [hiter, ← hσ_ord, pow_orderOf_eq_one]; ext <;> rfl

omit [NumberField F] in
private lemma twistedNorm_conj_galois [Field L] [NumberField L] [Algebra F L]
    (D : QuatAlg F) (σ : L ≃ₐ[F] L) (n : ℕ) (h δ : (baseChangeQuat D L).Carrierˣ) :
    globalTwistedNorm D σ n (h⁻¹ * δ * galoisCarrier D σ h) =
      h⁻¹ * globalTwistedNorm D σ n δ * (galoisCarrier D σ)^[n] h := by
  induction n with
  | zero => simp [globalTwistedNorm]
  | succ n ih =>
    rw [globalTwistedNorm, ih, globalTwistedNorm, map_mul, map_mul, map_inv,
      Function.iterate_succ_apply']; group

omit [NumberField F] in
private lemma globalTwistedNorm_mul_center [Field L] [NumberField L] [Algebra F L]
    (D : QuatAlg F) (σ : L ≃ₐ[F] L) (n : ℕ) (δ : (baseChangeQuat D L).Carrierˣ) (a : Lˣ) :
    let sc : Lˣ →* (baseChangeQuat D L).Carrierˣ :=
      Units.map (algebraMap L (baseChangeQuat D L).Carrier).toMonoidHom
    globalTwistedNorm D σ n (δ * sc a) =
      globalTwistedNorm D σ n δ * sc (∏ i ∈ Finset.range n, Units.map (σ ^ i).toMonoidHom a) := by
  intro sc
  have hcomm (u : Lˣ) (y : (baseChangeQuat D L).Carrierˣ) : sc u * y = y * sc u :=
    Units.ext (Algebra.commutes u.val y.val)
  have hgal (u : Lˣ) : galoisCarrier D σ (sc u) = sc (Units.map σ.toMonoidHom u) :=
    Units.ext (QuaternionAlgebra.ext rfl (by simp [sc, galoisCarrier])
      (by simp [sc, galoisCarrier]) (by simp [sc, galoisCarrier]))
  induction n with
  | zero => simp [globalTwistedNorm]
  | succ n ih =>
    have hcongr : (∏ x ∈ Finset.range n, Units.map σ.toMonoidHom (Units.map (σ ^ x).toMonoidHom a)) =
        ∏ k ∈ Finset.range n, Units.map (σ ^ (k + 1)).toMonoidHom a :=
      Finset.prod_congr rfl fun i _ ↦ Units.ext <| by
        change σ ((σ ^ i) a.val) = (σ ^ (i + 1)) a.val; rw [pow_succ', AlgEquiv.mul_apply]
    have h0 : Units.map (σ ^ 0).toMonoidHom a = a := Units.ext rfl
    rw [globalTwistedNorm, ih, map_mul, hgal, map_prod, hcongr, Finset.prod_range_succ', h0,
      globalTwistedNorm, ← mul_assoc (δ * sc a), mul_assoc δ (sc a), hcomm a, ← mul_assoc,
      mul_assoc (δ * _), ← map_mul, mul_comm a]

theorem regroupingAux_twisted_stab_mod_center_eq_of_trd_ne_zero [Field L] [NumberField L]
    [Algebra F L] (D : QuatAlg F) {p : ℕ} (hp : p.Prime) [IsGalois F L]
    (hdeg : Module.finrank F L = p) (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p) :
    (∀ (γ h : D.Carrierˣ), γ.val.re ≠ 0 →
      QuotientGroup.mk (h⁻¹ * γ * h) = (QuotientGroup.mk γ : D.Carrierˣ ⧸ quatCenterSubgroup D) →
      h⁻¹ * γ * MonoidHom.id _ h = γ) ∧
    (∀ (δ h : (baseChangeQuat D L).Carrierˣ), (globalTwistedNorm D σ p δ).val.re ≠ 0 →
      QuotientGroup.mk (h⁻¹ * δ * galoisCarrier D σ h) =
        (QuotientGroup.mk δ : (baseChangeQuat D L).Carrierˣ ⧸
          quatCenterSubgroup (baseChangeQuat D L)) →
      ∃ z ∈ quatCenterSubgroup (baseChangeQuat D L),
        (z * h)⁻¹ * δ * galoisCarrier D σ (z * h) = δ) := by
  refine ⟨fun γ h hre hq ↦ ?_, fun δ h hre hq ↦ ?_⟩
  · obtain ⟨a, ha⟩ := QuotientGroup.eq.mp hq.symm
    have heq : h⁻¹ * γ * h = γ * Units.map (algebraMap F D.Carrier).toMonoidHom a := by
      rw [ha]; group
    have hre_eq := congrArg (fun x : D.Carrierˣ ↦ x.val.re) heq
    rw [re_conj_quat] at hre_eq
    have ha1 : a = 1 := Units.ext <| mul_left_cancel₀ hre <| by
      simpa [Algebra.algebraMap_eq_smul_one, mul_comm] using hre_eq.symm
    rw [MonoidHom.id_apply, heq, ha1, map_one, mul_one]
  · obtain ⟨a, ha⟩ := QuotientGroup.eq.mp hq.symm
    let sc : Lˣ →* (baseChangeQuat D L).Carrierˣ :=
      Units.map (algebraMap L (baseChangeQuat D L).Carrier).toMonoidHom
    have heq : h⁻¹ * δ * galoisCarrier D σ h = δ * sc a := by rw [ha]; group
    have hnorm := congrArg (globalTwistedNorm D σ p) heq
    rw [twistedNorm_conj_galois, galoisCarrier_iterate_orderOf D σ hσ_ord,
      globalTwistedNorm_mul_center] at hnorm
    have hre_eq := congrArg (fun x : (baseChangeQuat D L).Carrierˣ ↦ x.val.re) hnorm
    rw [re_conj_quat] at hre_eq
    set prod_a : Lˣ := ∏ i ∈ Finset.range p, Units.map (σ ^ i).toMonoidHom a
    have hprod1 : prod_a.val = 1 := mul_left_cancel₀ hre <| by
      simpa [sc, Algebra.algebraMap_eq_smul_one, mul_comm] using hre_eq.symm
    have hprod_eq : ∏ i ∈ Finset.range p, (σ ^ i) a.val = 1 := by
      simpa [prod_a, Units.coe_prod] using hprod1
    have hcard : Nat.card (L ≃ₐ[F] L) = p := by rw [IsGalois.card_aut_eq_finrank F L, hdeg]
    have : Finite (L ≃ₐ[F] L) := Nat.finite_of_card_ne_zero (hcard ▸ hp.ne_zero)
    have hinj (i j : Fin p) (hij : (i : ℕ) ≤ j) (he : σ ^ (i : ℕ) = σ ^ (j : ℕ)) : i = j := by
      have hsub : σ ^ ((j : ℕ) - i) = 1 :=
        mul_right_cancel (b := σ ^ (i : ℕ)) (by rw [← pow_add, Nat.sub_add_cancel hij, one_mul, he])
      exact Fin.ext (by
        have := Nat.eq_zero_of_dvd_of_lt (hσ_ord ▸ orderOf_dvd_of_pow_eq_one hsub)
          (lt_of_le_of_lt (Nat.sub_le _ _) j.isLt); omega)
    have hbij : Function.Bijective (fun i : Fin p ↦ σ ^ (i : ℕ)) :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun i j hij ↦ (le_total (i : ℕ) j).elim (fun h ↦ hinj i j h hij)
          (fun h ↦ (hinj j i h hij.symm).symm), by rw [Fintype.card_fin, Fintype.card_eq_nat_card, hcard]⟩
    have hnorm_a : Algebra.norm F a.val = 1 := (algebraMap F L).injective <| by
      rw [Algebra.norm_eq_prod_automorphisms F a.val, map_one,
        ← Fintype.prod_bijective _ hbij _ _ (fun _ ↦ rfl),
        Fin.prod_univ_eq_prod_range (fun i ↦ (σ ^ i) a.val) p, hprod_eq]
    have : Fact p.Prime := ⟨hp⟩
    have : IsCyclic (L ≃ₐ[F] L) := isCyclic_of_prime_card hcard
    obtain ⟨b, hb⟩ := groupCohomology.exists_div_of_norm_eq_one (K := F) (L := L) (fun g ↦
      Subgroup.eq_top_of_card_eq (Subgroup.zpowers σ) (by rw [Nat.card_zpowers, hσ_ord, hcard]) ▸
        Subgroup.mem_top g) hnorm_a
    have hba : b⁻¹ * Units.map σ.toMonoidHom b * a = 1 := Units.ext <| by
      have hne : σ b.val ≠ 0 := (σ.map_ne_zero_iff).mpr b.ne_zero
      have hb' := hb.symm; rw [eq_div_iff hne] at hb'
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, Units.val_one]
      change b.val⁻¹ * σ b.val * a.val = 1; field_simp [b.ne_zero, hne]; linear_combination hb'
    refine ⟨sc b, ⟨b, rfl⟩, ?_⟩
    have hgal_b : galoisCarrier D σ (sc b) = sc (Units.map σ.toMonoidHom b) :=
      Units.ext (QuaternionAlgebra.ext rfl (by simp [sc, galoisCarrier])
        (by simp [sc, galoisCarrier]) (by simp [sc, galoisCarrier]))
    have hc (u : Lˣ) (y : (baseChangeQuat D L).Carrierˣ) : sc u * y = y * sc u :=
      Units.ext (Algebra.commutes _ _)
    have h_inv : (sc b)⁻¹ = sc b⁻¹ := (map_inv sc b).symm
    simp only [mul_inv_rev, map_mul (galoisCarrier D σ), hgal_b, h_inv]
    calc h⁻¹ * sc b⁻¹ * δ * (sc (Units.map σ.toMonoidHom b) * galoisCarrier D σ h)
        = h⁻¹ * (δ * sc b⁻¹) * (sc (Units.map σ.toMonoidHom b) * galoisCarrier D σ h) := by
          rw [mul_assoc h⁻¹ (sc b⁻¹) δ, hc b⁻¹ δ]
      _ = h⁻¹ * δ * (sc (b⁻¹ * Units.map σ.toMonoidHom b) * galoisCarrier D σ h) := by
          rw [map_mul]; group
      _ = (h⁻¹ * δ * galoisCarrier D σ h) * sc (b⁻¹ * Units.map σ.toMonoidHom b) := by
          rw [hc (b⁻¹ * Units.map σ.toMonoidHom b)]; group
      _ = δ * sc (b⁻¹ * Units.map σ.toMonoidHom b * a) := by
          rw [heq, mul_assoc, ← map_mul, mul_comm a]
      _ = δ := by rw [hba, map_one, mul_one]

lemma regroupingAux_diagEmb_inj (D : QuatAlg F) : Function.Injective D.diagEmb := fun _ _ h ↦
  let ⟨w⟩ : Nonempty (New.FinPlace F) :=
    (IsDedekindDomain.HeightOneSpectrum.equivMaximalSpectrum (RingOfIntegers.not_isField F)).nonempty
  have : Nontrivial (New.𝔸f F) := (New.evalAt w).domain_nontrivial
  have hinj : Function.Injective (algebraMap F (New.𝔸f F)) := RingHom.injective _
  have hv := congrArg Units.val h
  Units.ext (QuaternionAlgebra.ext (hinj (congrArg QuaternionAlgebra.re hv))
    (hinj (congrArg QuaternionAlgebra.imI hv)) (hinj (congrArg QuaternionAlgebra.imJ hv))
    (hinj (congrArg QuaternionAlgebra.imK hv)))

lemma regroupingAux_diagEmb_center_mem (D : QuatAlg F) {z : D.Carrierˣ}
    (hz : z ∈ quatCenterSubgroup D) :
    D.diagEmb z ∈ D.scalarAdelic.range ∧ ∀ g : D.QuatAdelic, D.diagEmb z * g = g * D.diagEmb z := by
  rcases hz with ⟨a, rfl⟩
  have hsc : D.diagEmb (Units.map (algebraMap F D.Carrier).toMonoidHom a) =
      D.scalarAdelic (New.principalIdele a) :=
    Units.ext (QuaternionAlgebra.ext rfl (by simp [QuatAlg.diagEmb, QuatAlg.scalarAdelic, quatMap])
      (by simp [QuatAlg.diagEmb, QuatAlg.scalarAdelic, quatMap])
      (by simp [QuatAlg.diagEmb, QuatAlg.scalarAdelic, quatMap]))
  exact ⟨⟨New.principalIdele a, hsc.symm⟩,
    fun g ↦ by rw [hsc]; exact Units.ext (Algebra.commutes (New.principalIdele a).val g.val)⟩

lemma regroupingAux_tau_D_mem_center (D : QuatAlg F) (τ : D.QuatAdelic ≃* D.QuatAdelic)
    (τ_D : D.Carrierˣ →* D.Carrierˣ) (hτ_diag : ∀ γ : D.Carrierˣ, τ (D.diagEmb γ) = D.diagEmb (τ_D γ))
    {z : D.Carrierˣ} (hz : z ∈ quatCenterSubgroup D) : τ_D z ∈ quatCenterSubgroup D := by
  have hcomm (γ : D.Carrierˣ) : τ_D z * γ = γ * τ_D z := regroupingAux_diagEmb_inj D <| by
    rw [map_mul, map_mul, ← hτ_diag]
    simpa using congrArg τ ((regroupingAux_diagEmb_center_mem D hz).2 (τ.symm (D.diagEmb γ)))
  let i₀ : D.Carrierˣ := ⟨⟨0, 1, 0, 0⟩, ⟨0, D.a⁻¹, 0, 0⟩, by ext <;> simp [D.ha], by ext <;> simp [D.ha]⟩
  let j₀ : D.Carrierˣ := ⟨⟨0, 0, 1, 0⟩, ⟨0, 0, D.b⁻¹, 0⟩, by ext <;> simp [D.hb], by ext <;> simp [D.hb]⟩
  have hi_eq := congrArg Units.val (hcomm i₀); have hj_eq := congrArg Units.val (hcomm j₀)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hJ : (τ_D z).val.imJ = 0 := mul_left_cancel₀ h2 <| by
    have := congrArg QuaternionAlgebra.imK hi_eq; simp [i₀] at this; linear_combination -this
  have hK : (τ_D z).val.imK = 0 := mul_left_cancel₀ (mul_ne_zero h2 D.hb) <| by
    have := congrArg QuaternionAlgebra.imI hj_eq; simp [j₀] at this; linear_combination this
  have hI : (τ_D z).val.imI = 0 := mul_left_cancel₀ h2 <| by
    have := congrArg QuaternionAlgebra.imK hj_eq; simp [j₀] at this; linear_combination this
  have hre : (τ_D z).val.re ≠ 0 := fun h0 ↦ (τ_D z).ne_zero (by ext <;> simp [h0, hI, hJ, hK])
  exact ⟨Units.mk0 (τ_D z).val.re hre, Units.ext (QuaternionAlgebra.ext rfl hI.symm hJ.symm hK.symm)⟩

omit [NumberField F] in
def regroupingAux_subTwistedConjSetoid (D : QuatAlg F) (τ_D : D.Carrierˣ →* D.Carrierˣ)
    (S : Subgroup D.Carrierˣ) : Setoid (D.Carrierˣ ⧸ quatCenterSubgroup D) where
  r q₁ q₂ := ∃ h ∈ S, QuotientGroup.mk (h⁻¹ * q₁.out * τ_D h) = q₂
  iseqv := ⟨fun _ ↦ ⟨1, S.one_mem, by simp⟩,
    fun {q₁ q₂} ⟨h, hhS, hh⟩ ↦ ⟨h⁻¹, S.inv_mem hhS, by
      have hm := QuotientGroup.eq.mp (hh.trans (Quotient.out_eq q₂).symm)
      rw [inv_inv, map_inv, twistedConj_mk_eq_aux D hm,
        show h * (h⁻¹ * q₁.out * τ_D h) * (τ_D h)⁻¹ = q₁.out by group]
      exact Quotient.out_eq q₁⟩,
    fun {q₁ q₂ q₃} ⟨h₁, h₁S, hh₁⟩ ⟨h₂, h₂S, hh₂⟩ ↦ ⟨h₁ * h₂, S.mul_mem h₁S h₂S, by
      have hm := QuotientGroup.eq.mp (hh₁.trans (Quotient.out_eq q₂).symm)
      rw [← hh₂, twistedConj_mk_eq_aux D hm, map_mul,
        show h₂⁻¹ * (h₁⁻¹ * q₁.out * τ_D h₁) * τ_D h₂ = (h₁ * h₂)⁻¹ * q₁.out * (τ_D h₁ * τ_D h₂) by group]⟩⟩

omit [NumberField F] in
def regroupingAux_subTwistedStab (D : QuatAlg F) (τ_D : D.Carrierˣ →* D.Carrierˣ)
    (S : Subgroup D.Carrierˣ) (δ : D.Carrierˣ) : Subgroup D.Carrierˣ where
  carrier := {h | h ∈ S ∧ QuotientGroup.mk (h⁻¹ * δ * τ_D h) =
    (QuotientGroup.mk δ : D.Carrierˣ ⧸ quatCenterSubgroup D)}
  one_mem' := ⟨S.one_mem, by simp⟩
  mul_mem' {a b} ha hb := ⟨S.mul_mem ha.1 hb.1, by
    rw [mul_inv_rev, map_mul, show (b⁻¹ * a⁻¹) * δ * (τ_D a * τ_D b) = b⁻¹ * (a⁻¹ * δ * τ_D a) * τ_D b by group,
      (twistedConj_mk_eq_aux D (QuotientGroup.eq.mp ha.2)).symm]; exact hb.2⟩
  inv_mem' {a} ha := ⟨S.inv_mem ha.1, by
    rw [inv_inv, map_inv, twistedConj_mk_eq_aux D (QuotientGroup.eq.mp ha.2),
      show a * (a⁻¹ * δ * τ_D a) * (τ_D a)⁻¹ = δ by group]⟩

omit [NumberField F] in
lemma regroupingAux_card_fiber_subTwistedConj (D : QuatAlg F) (τ_D : D.Carrierˣ →* D.Carrierˣ)
    (S : Subgroup D.Carrierˣ) (o : Quotient (regroupingAux_subTwistedConjSetoid D τ_D S)) :
    (regroupingAux_subTwistedStab D τ_D S o.out.out).relIndex S =
      Nat.card {q : D.Carrierˣ ⧸ quatCenterSubgroup D //
        Quotient.mk (regroupingAux_subTwistedConjSetoid D τ_D S) q = o} := by
  let δ := o.out.out
  let ψ (h : S) : {q : D.Carrierˣ ⧸ quatCenterSubgroup D //
      Quotient.mk (regroupingAux_subTwistedConjSetoid D τ_D S) q = o} :=
    ⟨QuotientGroup.mk ((h : D.Carrierˣ) * δ * (τ_D h)⁻¹), by
      rw [← Quotient.out_eq o]; symm; exact Quotient.sound ⟨h.1⁻¹, S.inv_mem h.prop, by simp [δ]⟩⟩
  have hrel (a b : S) : (QuotientGroup.leftRel ((regroupingAux_subTwistedStab D τ_D S δ).subgroupOf S)) a b ↔ ψ a = ψ b := by
    rw [QuotientGroup.leftRel_apply]
    have hmem : (a⁻¹ * b : S) ∈ (regroupingAux_subTwistedStab D τ_D S δ).subgroupOf S ↔
        QuotientGroup.mk ((b.1⁻¹ * a.1) * δ * ((τ_D a.1)⁻¹ * τ_D b.1)) =
          (QuotientGroup.mk δ : D.Carrierˣ ⧸ quatCenterSubgroup D) := by
      change (a.1⁻¹ * b.1 ∈ S ∧ QuotientGroup.mk ((a.1⁻¹ * b.1)⁻¹ * δ * τ_D (a.1⁻¹ * b.1)) =
        QuotientGroup.mk δ) ↔ _
      simp [S.mul_mem (S.inv_mem a.prop) b.prop, mul_inv_rev, map_mul, map_inv, mul_assoc]
    rw [hmem, Subtype.ext_iff]
    exact ⟨fun hq ↦ by simpa [ψ, mul_assoc] using (twistedConj_mk_eq_aux D (a := b.1) (b := (τ_D b.1)⁻¹) (QuotientGroup.eq.mp hq)).symm,
      fun hq ↦ by simpa [ψ, mul_assoc] using (twistedConj_mk_eq_aux D (a := b.1⁻¹) (b := τ_D b.1) (QuotientGroup.eq.mp hq)).symm⟩
  have hsurj : Function.Surjective ψ := fun ⟨q, hq⟩ ↦ by
    rw [← Quotient.out_eq o] at hq
    obtain ⟨h, hS, hh⟩ := Quotient.exact hq.symm
    exact ⟨⟨h⁻¹, S.inv_mem hS⟩, Subtype.ext (by simpa [ψ, δ] using hh)⟩
  exact Nat.card_congr (Equiv.ofBijective (Quotient.lift ψ fun _ _ h ↦ (hrel _ _).mp h)
    ⟨fun x y ↦ Quotient.inductionOn₂ x y fun a b h ↦ Quotient.sound ((hrel a b).mpr h),
      fun q ↦ let ⟨h, hh⟩ := hsurj q; ⟨QuotientGroup.mk h, hh⟩⟩)

lemma regroupingAux_classSum_idx_match (D : QuatAlg F) (ZK : Subgroup D.QuatAdelic)
    (τ_D : D.Carrierˣ →* D.Carrierˣ)
    {c_out x_out : D.QuatAdelic} {δ₀ δ₁ h₀ h₁ : D.Carrierˣ} {k₁ : D.QuatAdelic}
    {C₀ C₁ : Subgroup D.Carrierˣ}
    (hC₀ : ∀ h, h ∈ C₀ ↔ h⁻¹ * δ₀ * τ_D h = δ₀)
    (hC₁ : ∀ h, h ∈ C₁ ↔ h⁻¹ * δ₁ * τ_D h = δ₁)
    (hh₀ : QuotientGroup.mk (h₀⁻¹ * δ₁ * τ_D h₀) =
      (QuotientGroup.mk δ₀ : D.Carrierˣ ⧸ quatCenterSubgroup D))
    (hh₁ : h₁⁻¹ * δ₁ * τ_D h₁ = δ₁) (hk₁ : k₁ ∈ ZK)
    (hx' : x_out = D.diagEmb (h₁ * h₀) * c_out * k₁)
    (hZ_le : quatCenterSubgroup D ≤ (ConjAct.toConjAct c_out • ZK).comap D.diagEmb)
    (hZ_stab : quatCenterSubgroup D ≤
      regroupingAux_subTwistedStab D τ_D ((ConjAct.toConjAct c_out • ZK).comap D.diagEmb) δ₀)
    (hstab : ∀ h : D.Carrierˣ, QuotientGroup.mk (h⁻¹ * δ₀ * τ_D h) =
      (QuotientGroup.mk δ₀ : D.Carrierˣ ⧸ quatCenterSubgroup D) →
      ∃ z ∈ quatCenterSubgroup D, z * h ∈ C₀) :
    (quatCenterSubgroup D).relIndex
      (regroupingAux_subTwistedStab D τ_D ((ConjAct.toConjAct c_out • ZK).comap D.diagEmb) δ₀) =
    ((C₁ ⊓ quatCenterSubgroup D).map D.diagEmb).relIndex
      (C₁.map D.diagEmb ⊓ (ConjAct.toConjAct x_out • ZK)) := by
  let Z_D := quatCenterSubgroup D
  let S_of (g : D.QuatAdelic) : Subgroup D.Carrierˣ := (ConjAct.toConjAct g • ZK).comap D.diagEmb
  let g₀ := h₁ * h₀; let e := (MulAut.conj g₀).toMonoidHom
  have hS_conj : (S_of x_out).comap e = S_of c_out := by
    ext γ
    have hsx (g : D.QuatAdelic) (γ' : D.Carrierˣ) : γ' ∈ S_of g ↔ g⁻¹ * D.diagEmb γ' * g ∈ ZK := by
      simp [S_of, Subgroup.mem_comap, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct]
    rw [Subgroup.mem_comap, hsx, hsx, show x_out⁻¹ * D.diagEmb (e γ) * x_out = k₁⁻¹ * (c_out⁻¹ * D.diagEmb γ * c_out) * k₁ by
      rw [hx']; dsimp [e, g₀]; simp only [map_mul, map_inv]; group]
    exact ⟨fun h ↦ (show c_out⁻¹ * D.diagEmb γ * c_out = k₁ * (k₁⁻¹ * (c_out⁻¹ * D.diagEmb γ * c_out) * k₁) * k₁⁻¹ by group) ▸
      ZK.mul_mem (ZK.mul_mem hk₁ h) (ZK.inv_mem hk₁), fun h ↦ ZK.mul_mem (ZK.mul_mem (ZK.inv_mem hk₁) h) hk₁⟩
  have hZ_conj : Z_D.comap e = Z_D := by
    ext z; change g₀ * z * g₀⁻¹ ∈ Z_D ↔ z ∈ Z_D
    exact ⟨fun h ↦ by simpa [mul_assoc] using (instNormalQuatCenterSubgroup D).conj_mem _ h g₀⁻¹,
      fun h ↦ (instNormalQuatCenterSubgroup D).conj_mem _ h g₀⟩
  have hH_conj : C₁.comap e = C₀ := by
    have hz₀ : (h₀⁻¹ * δ₁ * τ_D h₀)⁻¹ * δ₀ ∈ Z_D := QuotientGroup.eq.mp hh₀
    let z₀ := (h₀⁻¹ * δ₁ * τ_D h₀)⁻¹ * δ₀
    have hcomm_z (γ : D.Carrierˣ) : z₀ * γ = γ * z₀ := by
      dsimp [z₀]; rcases hz₀ with ⟨a, ha⟩; rw [← ha]; exact Units.ext (Algebra.commutes a.val γ.val)
    have ho_eq : δ₀ = z₀ * (h₀⁻¹ * δ₁ * τ_D h₀) := by rw [hcomm_z]; dsimp [z₀]; group
    have hstep : g₀⁻¹ * δ₁ * τ_D g₀ = h₀⁻¹ * δ₁ * τ_D h₀ := by
      dsimp [g₀]; rw [mul_inv_rev, map_mul, show h₀⁻¹ * h₁⁻¹ * δ₁ * (τ_D h₁ * τ_D h₀) = h₀⁻¹ * (h₁⁻¹ * δ₁ * τ_D h₁) * τ_D h₀ by group, hh₁]
    have hzw (γ a : D.Carrierˣ) : γ⁻¹ * (z₀ * a) * τ_D γ = z₀ * (γ⁻¹ * a * τ_D γ) := by
      rw [← mul_assoc γ⁻¹ z₀, ← hcomm_z γ⁻¹]; group
    ext γ; rw [Subgroup.mem_comap, hC₁, hC₀]
    change (g₀ * γ * g₀⁻¹)⁻¹ * δ₁ * τ_D (g₀ * γ * g₀⁻¹) = δ₁ ↔ γ⁻¹ * δ₀ * τ_D γ = δ₀
    rw [show (g₀ * γ * g₀⁻¹)⁻¹ * δ₁ * τ_D (g₀ * γ * g₀⁻¹) = δ₁ ↔ γ⁻¹ * (h₀⁻¹ * δ₁ * τ_D h₀) * τ_D γ = h₀⁻¹ * δ₁ * τ_D h₀ from by
      rw [← hstep]
      exact ⟨fun h ↦ by calc γ⁻¹ * (g₀⁻¹ * δ₁ * τ_D g₀) * τ_D γ = g₀⁻¹ * ((g₀ * γ * g₀⁻¹)⁻¹ * δ₁ * τ_D (g₀ * γ * g₀⁻¹)) * τ_D g₀ := by simp only [mul_inv_rev, inv_inv, map_mul, map_inv]; group
          _ = _ := by rw [h],
        fun h ↦ by calc (g₀ * γ * g₀⁻¹)⁻¹ * δ₁ * τ_D (g₀ * γ * g₀⁻¹) = g₀ * (γ⁻¹ * (g₀⁻¹ * δ₁ * τ_D g₀) * τ_D γ) * (τ_D g₀)⁻¹ := by simp only [mul_inv_rev, inv_inv, map_mul, map_inv]; group
          _ = g₀ * (g₀⁻¹ * δ₁ * τ_D g₀) * (τ_D g₀)⁻¹ := by rw [h]
          _ = δ₁ := by group⟩]
    exact ⟨fun h ↦ by rw [ho_eq, hzw, h], fun h ↦ mul_left_cancel (by rw [← hzw, ← ho_eq, h])⟩
  have hinf_map : C₁.map D.diagEmb ⊓ (ConjAct.toConjAct x_out • ZK) = (C₁ ⊓ S_of x_out).map D.diagEmb := by
    ext y; simp only [Subgroup.mem_inf, Subgroup.mem_map, S_of, Subgroup.mem_comap]
    constructor
    · rintro ⟨⟨g, hg, rfl⟩, hy⟩; exact ⟨g, ⟨hg, hy⟩, rfl⟩
    · rintro ⟨g, ⟨hg, hy⟩, rfl⟩; exact ⟨⟨g, hg, rfl⟩, hy⟩
  have hstab_sup : (C₀ ⊓ S_of c_out) ⊔ Z_D = regroupingAux_subTwistedStab D τ_D (S_of c_out) δ₀ := by
    refine le_antisymm (sup_le (fun h ⟨hh1, hh2⟩ ↦ ⟨hh2, by rw [(hC₀ h).mp hh1]⟩) hZ_stab) fun h ⟨hS, hh⟩ ↦ ?_
    obtain ⟨z, hz, hzh⟩ := hstab h hh
    rw [show h = z⁻¹ * (z * h) by group]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_right (Z_D.inv_mem hz)) (Subgroup.mem_sup_left ⟨hzh, (S_of c_out).mul_mem (hZ_le hz) hS⟩)
  have he_surj : Function.Surjective e := (MulAut.conj g₀).surjective
  rw [hinf_map, Subgroup.relIndex_map_map_of_injective _ _ (regroupingAux_diagEmb_inj D),
    ← Subgroup.map_comap_eq_self_of_surjective he_surj (C₁ ⊓ S_of x_out),
    ← Subgroup.relIndex_comap, Subgroup.comap_inf, Subgroup.comap_inf, hH_conj, hS_conj, hZ_conj,
    show C₀ ⊓ Z_D = Z_D ⊓ (C₀ ⊓ S_of c_out) by
      ext γ; simp only [Subgroup.mem_inf]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1, hZ_le h2⟩, fun ⟨h2, h1, _⟩ ↦ ⟨h1, h2⟩⟩,
    Subgroup.inf_relIndex_right, ← hstab_sup, Subgroup.relIndex_sup_right]

end RegroupingAux
end Lib.HilbertGalois.BaseChange
