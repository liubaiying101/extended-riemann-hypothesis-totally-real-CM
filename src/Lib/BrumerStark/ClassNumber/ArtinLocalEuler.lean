module

public import Lib.BrumerStark.ClassNumber.ArtinCharSum
import Lib.ClassField.Places.ProfiniteGalois
import Lib.ClassField.Places.ValuationSubrings
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Local Euler factors in a tower (DK Lemma 5.3)

`local_euler_tower_eq`: for `F ⊆ K ⊆ H`, the local Euler factors of `ρ : Gal(H/K) →* ℂˣ` at the
primes of `K` above `v` multiply to the product of the local Euler factors at `v` of all
`ψ : Gal(H/F) →* ℂˣ` restricting to `ρ`.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.ClassNumber

lemma local_euler_tower_eq
    (F K H : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Field H] [NumberField H] [Algebra F K] [Algebra K H] [Algebra F H] [IsScalarTower F K H]
    [IsAbelianGalois F H] [IsAbelianGalois K H]
    (v : HeightOneSpectrum (𝓞 F)) (ρ : (H ≃ₐ[K] H) →* ℂˣ) :
    open Classical in
    (∀ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 K),
        Ideal.absNorm Q = Ideal.absNorm v.asIdeal ^ v.asIdeal.inertiaDegIn (𝓞 K)) ∧
      ∀ X : ℂ,
        ∏ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 K),
          ((1 : ℂ) - (New.Tower.toAlpogeHecke (galCharToHecke K H ρ)
            (galCharToHecke_isFiniteOrder K H ρ)).coeff Q *
              X ^ v.asIdeal.inertiaDegIn (𝓞 K)) =
        ∏ ψ ∈ Finset.univ.filter (fun ψ : (H ≃ₐ[F] H) →* ℂˣ ↦ ψ.comp (galIncl F K H) = ρ),
          ((1 : ℂ) - (New.Tower.toAlpogeHecke (galCharToHecke F H ψ)
            (galCharToHecke_isFiniteOrder F H ψ)).coeff v.asIdeal * X) := by
  classical
  have : IsAbelianGalois F K := IsAbelianGalois.tower_bot F K H
  have hnorm : ∀ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 K),
      Ideal.absNorm Q = Ideal.absNorm v.asIdeal ^ v.asIdeal.inertiaDegIn (𝓞 K) := fun Q hQ ↦ by
    have hQp := (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 K)).mp hQ
    have _ := hQp.2
    let u : HeightOneSpectrum (𝓞 K) := ⟨Q, hQp.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
    have := v.isMaximal; have := u.isMaximal
    have := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    have := Ring.HasFiniteQuotients.finiteQuotient u.ne_bot
    let _ := Ideal.Quotient.field v.asIdeal; let _ := Ideal.Quotient.field u.asIdeal
    let _ : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
    let _ : Fintype (𝓞 K ⧸ u.asIdeal) := Fintype.ofFinite _
    rw [Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal u.asIdeal (K ≃ₐ[F] K),
      Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal u.asIdeal, Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
    exact (Nat.card_eq_fintype_card (α := 𝓞 K ⧸ u.asIdeal)).trans
      ((Module.card_eq_pow_finrank (K := 𝓞 F ⧸ v.asIdeal) (V := 𝓞 K ⧸ u.asIdeal)).trans
        (congrArg (· ^ _) (Nat.card_eq_fintype_card (α := 𝓞 F ⧸ v.asIdeal)).symm))
  refine ⟨hnorm, fun X ↦ ?_⟩
  have hv_max : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨u₀_I, hu₀_max, hu₀_under⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 K) v.asIdeal
    fun _ hx ↦ by rw [RingHom.mem_ker] at hx; rw [FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 K) (hx.trans (map_zero _).symm)]; exact v.asIdeal.zero_mem
  have hu₀_lo : u₀_I.LiesOver v.asIdeal := ⟨hu₀_under.symm⟩
  let u₀ : HeightOneSpectrum (𝓞 K) := ⟨u₀_I, hu₀_max.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot u₀_I⟩
  obtain ⟨w₀_I, hw₀_max, hw₀_under⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 H) u₀.asIdeal
    fun _ hx ↦ by rw [RingHom.mem_ker] at hx; rw [FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 H) (hx.trans (map_zero _).symm)]; exact u₀.asIdeal.zero_mem
  have hw₀_u : w₀_I.LiesOver u₀.asIdeal := ⟨hw₀_under.symm⟩
  let w₀ : HeightOneSpectrum (𝓞 H) := ⟨w₀_I, hw₀_max.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot u₀.ne_bot w₀_I⟩
  have hw₀_v : w₀.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.trans w₀.asIdeal u₀.asIdeal v.asIdeal
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAt F w₀.asIdeal w₀.ne_bot
  let π : (H ≃ₐ[F] H) →* (K ≃ₐ[F] K) := AlgEquiv.restrictNormalHom K
  have hπ_ker : π.ker = (galIncl F K H).range := by
    ext g; refine ⟨fun hg ↦ ⟨{ g.toRingEquiv with commutes' := fun x ↦
      (AlgEquiv.restrictNormal_commutes g K x).symm.trans (congrArg (algebraMap K H) (DFunLike.congr_fun hg x)) },
      AlgEquiv.ext fun _ ↦ rfl⟩, fun ⟨k, hk⟩ ↦ by
        subst hk; ext x; exact FaithfulSMul.algebraMap_injective K H
          ((AlgEquiv.restrictNormal_commutes (galIncl F K H k) K x).trans (k.commutes x))⟩
  let IwH := w₀.asIdeal.inertia (H ≃ₐ[F] H)
  let IwK := w₀.asIdeal.inertia (H ≃ₐ[K] H)
  let IuK := u₀.asIdeal.inertia (K ≃ₐ[F] K)
  have hIw_map : IwH.map π = IuK := by
    have hle : IwH.map π ≤ IuK := by
      rintro _ ⟨g, hg, rfl⟩ y
      change π g • y - y ∈ Submodule.toAddSubgroup u₀.asIdeal
      rw [← hw₀_under]; change algebraMap (𝓞 K) (𝓞 H) (π g • y - y) ∈ w₀.asIdeal
      rw [map_sub, show algebraMap (𝓞 K) (𝓞 H) (π g • y) = g • algebraMap (𝓞 K) (𝓞 H) y from
        Subtype.ext (AlgEquiv.restrictNormal_commutes g K (y : K))]
      exact hg (algebraMap (𝓞 K) (𝓞 H) y)
    let f : IwK →* IwH.subgroupOf (galIncl F K H).range :=
      ⟨⟨fun k ↦ ⟨⟨galIncl F K H k.1, k.1, rfl⟩, fun x ↦ k.2 x⟩, Subtype.ext (Subtype.ext (map_one _))⟩,
        fun _ _ ↦ Subtype.ext (Subtype.ext (map_mul _ _ _))⟩
    have hker_card : Nat.card (IwH.subgroupOf (galIncl F K H).range) = Nat.card IwK :=
      (Nat.card_congr (MulEquiv.ofBijective f ⟨fun _ _ h ↦ Subtype.ext (galIncl_injective F K H (by
        simpa [f] using congrArg (fun z : ↥(IwH.subgroupOf (galIncl F K H).range) ↦ (z : H ≃ₐ[F] H)) h)),
        fun ⟨⟨val, k, hk⟩, hkIw⟩ ↦ ⟨⟨k, fun x ↦ by
          have h1 := hkIw x; change val • x - x ∈ Submodule.toAddSubgroup w₀.asIdeal at h1; rwa [← hk] at h1⟩,
          Subtype.ext (Subtype.ext hk)⟩⟩).toEquiv).symm
    have : Finite (𝓞 K ⧸ u₀.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient u₀.ne_bot
    have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    have hK_card : Nat.card IwK = w₀.asIdeal.ramificationIdx (𝓞 K) := by
      rw [Ideal.card_inertia_eq_ramificationIdxIn u₀.asIdeal w₀.asIdeal, Ideal.ramificationIdxIn_eq_ramificationIdx u₀.asIdeal w₀.asIdeal (H ≃ₐ[K] H)]
    have hF_card : Nat.card IwH = w₀.asIdeal.ramificationIdx (𝓞 F) := by
      rw [Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal w₀.asIdeal, Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w₀.asIdeal (H ≃ₐ[F] H)]
    have hu_card : Nat.card IuK = u₀.asIdeal.ramificationIdx (𝓞 F) := by
      rw [Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal u₀.asIdeal, Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal u₀.asIdeal (K ≃ₐ[F] K)]
    have hpi_card : Nat.card IwH = Nat.card IwK * Nat.card (IwH.map π) := by
      have h1 := Subgroup.card_mul_index (π.domRestrict IwH).ker
      have h2 : Nat.card (π.domRestrict IwH).ker = Nat.card IwK := by
        rw [← hker_card]; refine Nat.card_congr
          { toFun := fun x ↦ ⟨⟨x.1.1, hπ_ker ▸ x.2⟩, x.1.2⟩
            invFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, by change π x.1.1 = 1; rw [← MonoidHom.mem_ker, hπ_ker]; exact x.1.2⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivRange (π.domRestrict IwH)).toEquiv,
        h2, show (π.domRestrict IwH).range = IwH.map π from by ext; simp [Subgroup.mem_map]] at h1
      exact h1.symm
    have htw := Ideal.ramificationIdx_tower (R := 𝓞 F) u₀.asIdeal w₀.asIdeal
    rw [← hF_card, ← hK_card, ← hu_card, hpi_card, mul_comm (Nat.card IwK)] at htw
    exact Subgroup.eq_of_le_of_card_ge hle (Nat.eq_of_mul_eq_mul_right Nat.card_pos htw).ge
  have hπσ : IsArithFrobAt (𝓞 F) (π σ) u₀.asIdeal := fun y ↦ by
    have hy := hσ (algebraMap (𝓞 K) (𝓞 H) y)
    rw [(Ideal.over_def w₀.asIdeal v.asIdeal).symm] at hy
    rw [(Ideal.over_def u₀.asIdeal v.asIdeal).symm]
    change π σ • y - y ^ Nat.card (𝓞 F ⧸ v.asIdeal) ∈ u₀.asIdeal
    rw [← hw₀_under]; change algebraMap (𝓞 K) (𝓞 H) (π σ • y - y ^ Nat.card (𝓞 F ⧸ v.asIdeal)) ∈ w₀.asIdeal
    rw [map_sub, map_pow, show algebraMap (𝓞 K) (𝓞 H) (π σ • y) = σ • algebraMap (𝓞 K) (𝓞 H) y from
      Subtype.ext (AlgEquiv.restrictNormal_commutes σ K (y : K))]
    exact hy
  let f₀ := v.asIdeal.inertiaDegIn (𝓞 K)
  have hord : orderOf (QuotientGroup.mk (π σ) : (K ≃ₐ[F] K) ⧸ IuK) = f₀ := by
    have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    have : Finite (𝓞 K ⧸ u₀.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient u₀.ne_bot
    let _ := Ideal.Quotient.field u₀.asIdeal; let _ : Fintype (𝓞 K ⧸ u₀.asIdeal) := Fintype.ofFinite _
    let _ := Ideal.Quotient.field v.asIdeal; let _ : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
    let q := Nat.card (𝓞 F ⧸ v.asIdeal)
    have hcard_u₀ : Fintype.card (𝓞 K ⧸ u₀.asIdeal) = q ^ f₀ := by
      rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard u₀.asIdeal,
        show q = Ideal.absNorm v.asIdeal from (Ideal.absNorm_eq_natCard v.asIdeal).symm]
      exact hnorm u₀.asIdeal ((IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 K)).mpr ⟨hu₀_max.isPrime, hu₀_lo⟩)
    have hiff : ∀ m : ℕ, (QuotientGroup.mk (π σ) : (K ≃ₐ[F] K) ⧸ IuK) ^ m = 1 ↔
        ∀ y : 𝓞 K ⧸ u₀.asIdeal, y ^ (q ^ m) = y := fun m ↦ by
      rw [← QuotientGroup.mk_pow, qmk_eq_one_iff]
      have hunder : Ideal.under (𝓞 F) u₀.asIdeal = v.asIdeal := hu₀_under
      refine ⟨fun hm y ↦ ?_, fun hy x ↦ ?_⟩
      · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [show q = Nat.card (𝓞 F ⧸ Ideal.under (𝓞 F) u₀.asIdeal) from
          congrArg (fun I ↦ Nat.card (𝓞 F ⧸ I)) hunder.symm,
          ← pow_smul_frob F K (π σ) u₀.asIdeal hπσ m x]; exact Ideal.Quotient.eq.mpr (hm x)
      · exact Ideal.Quotient.eq.mp (by rw [pow_smul_frob F K (π σ) u₀.asIdeal hπσ m x, hunder, hy (Ideal.Quotient.mk u₀.asIdeal x)])
    refine orderOf_eq_iff (Nat.pos_of_ne_zero fun hz ↦ (Fintype.one_lt_card (α := 𝓞 K ⧸ u₀.asIdeal)).ne'
      (by rw [hcard_u₀, hz, pow_zero])) |>.mpr ⟨by rw [hiff]; intro y; rw [← hcard_u₀, FiniteField.pow_card], fun m hm hm_pos ↦ ?_⟩
    rw [ne_eq, hiff]; intro hpow
    let P : Polynomial (𝓞 K ⧸ u₀.asIdeal) := Polynomial.X ^ (q ^ m) - Polynomial.X
    have hq_gt : 1 < q := by simpa [q, Nat.card_eq_fintype_card] using Fintype.one_lt_card (α := 𝓞 F ⧸ v.asIdeal)
    have hlt : 1 < q ^ m := one_lt_pow₀ hq_gt hm_pos.ne'
    have hP_ne : P ≠ 0 := fun h0 ↦ by
      have hd := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simpa using hlt), Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at hd
      omega
    have hle : q ^ f₀ ≤ q ^ m := calc q ^ f₀ = (Finset.univ : Finset (𝓞 K ⧸ u₀.asIdeal)).card := by rw [Finset.card_univ, hcard_u₀]
      _ ≤ P.roots.toFinset.card := Finset.card_le_card_of_injOn id
          (fun y _ ↦ Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr (by simp [P, hpow y]))) fun _ _ _ _ h ↦ h
      _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ q ^ m := le_trans (Polynomial.natDegree_sub_le _ _) (by simpa [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] using hlt.le)
    exact absurd (Nat.pow_lt_pow_right hq_gt hm) hle.not_gt
  let qH : (H ≃ₐ[F] H) →* ((H ≃ₐ[F] H) ⧸ IwH) := QuotientGroup.mk' IwH
  let A := (H ≃ₐ[F] H) ⧸ IwH
  let H₀ : Subgroup A := (galIncl F K H).range.map qH
  let xA : A := qH σ
  let pBar : A →* ((K ≃ₐ[F] K) ⧸ IuK) := QuotientGroup.lift IwH ((QuotientGroup.mk' IuK).comp π)
    fun g hg ↦ by simp [← hIw_map]; exact ⟨g, hg, rfl⟩
  have hpBar_surj : Function.Surjective pBar := fun y ↦ by
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective y; obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective H k; exact ⟨qH g, rfl⟩
  have hpBar_ker : pBar.ker = H₀ := by
    ext a; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    change pBar (qH g) = 1 ↔ qH g ∈ H₀
    rw [show pBar (qH g) = QuotientGroup.mk (π g) from rfl, qmk_eq_one_iff, ← hIw_map, Subgroup.mem_map]
    refine ⟨fun ⟨γ, hγ, hπγ⟩ ↦ ⟨g * γ⁻¹, by rw [← hπ_ker, SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hπγ, mul_inv_cancel],
      by rw [map_mul, map_inv, show qH γ = 1 from (qmk_eq_one_iff IwH γ).mpr hγ, inv_one, mul_one]⟩,
      fun ⟨h, ⟨k, hk⟩, hqh⟩ ↦ by subst hk; refine ⟨(galIncl F K H k)⁻¹ * g, QuotientGroup.eq.mp hqh, ?_⟩; simp [map_mul, map_inv, show π (galIncl F K H k) = 1 from by rw [← MonoidHom.mem_ker, hπ_ker]; exact ⟨k, rfl⟩]⟩
  let eA : (A ⧸ H₀) ≃* ((K ≃ₐ[F] K) ⧸ IuK) :=
    (QuotientGroup.quotientMulEquivOfEq hpBar_ker.symm).trans (QuotientGroup.quotientKerEquivOfSurjective pBar hpBar_surj)
  have hordA : orderOf (QuotientGroup.mk xA : A ⧸ H₀) = f₀ := by
    rw [← MulEquiv.orderOf_eq eA _, show eA (QuotientGroup.mk xA) = QuotientGroup.mk (π σ) from rfl, hord]
  have hcard_idx : Nat.card (A ⧸ (H₀ ⊔ Subgroup.zpowers xA)) = (IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 K)).card := by
    let Z : Subgroup (A ⧸ H₀) := Subgroup.zpowers (QuotientGroup.mk xA)
    let f : A →* ((A ⧸ H₀) ⧸ Z) := (QuotientGroup.mk' Z).comp (QuotientGroup.mk' H₀)
    have hf_ker : f.ker = H₀ ⊔ Subgroup.zpowers xA := by
      ext a; simp only [MonoidHom.mem_ker, f, MonoidHom.comp_apply, QuotientGroup.mk'_apply, qmk_eq_one_iff, Z, Subgroup.mem_zpowers_iff]
      refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ha ↦ ?_⟩
      · have hmem : xA ^ n * a⁻¹ ∈ H₀ := by
          rw [← qmk_eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_zpow]
          change (QuotientGroup.mk xA : A ⧸ H₀) ^ n * (QuotientGroup.mk a : A ⧸ H₀)⁻¹ = 1
          rw [← hn, mul_inv_cancel]
        rw [show a = (xA ^ n * a⁻¹)⁻¹ * xA ^ n by group]
        exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (H₀.inv_mem hmem)) (Subgroup.mem_sup_right ⟨n, rfl⟩)
      · rcases Subgroup.mem_sup.mp ha with ⟨h, hh, b, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, by simp [(qmk_eq_one_iff H₀ h).mpr hh]⟩
    have hq_equiv := (QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f ((QuotientGroup.mk'_surjective Z).comp (QuotientGroup.mk'_surjective H₀)))
    have h1 := Subgroup.card_mul_index Z
    rw [Subgroup.index_eq_card, Nat.card_zpowers, hordA, Nat.card_congr eA.toEquiv] at h1
    have h2 : Nat.card ((K ≃ₐ[F] K) ⧸ IuK) * Nat.card IuK = Nat.card (K ≃ₐ[F] K) := by
      rw [← Subgroup.index_eq_card, mul_comm]; exact Subgroup.card_mul_index IuK
    have : Finite (K ≃ₐ[F] K) := inferInstance
    have : IsGaloisGroup (K ≃ₐ[F] K) (𝓞 F) (𝓞 K) := inferInstance
    have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    have h3 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 K) (K ≃ₐ[F] K)
    rw [← Ideal.card_inertia_eq_ramificationIdxIn (G := K ≃ₐ[F] K) v.asIdeal u₀.asIdeal, ← h2, ← h1] at h3
    have hncard := (Nat.eq_of_mul_eq_mul_right (mul_pos (hord ▸ orderOf_pos _) (Nat.card_pos (α := IuK)))
      (show (v.asIdeal.primesOver (𝓞 K)).ncard * (f₀ * Nat.card IuK) = Nat.card ((A ⧸ H₀) ⧸ Z) * (f₀ * Nat.card IuK) by nlinarith [h3])).symm
    rw [Nat.card_congr hq_equiv.toEquiv, hncard, ← IsDedekindDomain.coe_primesOverFinset v.ne_bot (𝓞 K), Set.ncard_coe_finset]
  have hw_inert : ∀ (u : HeightOneSpectrum (𝓞 K)), u.asIdeal.LiesOver v.asIdeal →
      ∃ w : HeightOneSpectrum (𝓞 H), w.asIdeal.LiesOver u.asIdeal ∧ w.asIdeal.inertia (H ≃ₐ[K] H) = IwK ∧
        ∀ σ₀ : H ≃ₐ[K] H, IsArithFrobAt (𝓞 K) σ₀ w₀.asIdeal → IsArithFrobAt (𝓞 K) σ₀ w.asIdeal := fun u hu ↦ by
    have hum : u.asIdeal.IsMaximal := u.isMaximal
    obtain ⟨α, hα⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal u₀.asIdeal u.asIdeal (K ≃ₐ[F] K)
    obtain ⟨β, hβ⟩ := AlgEquiv.restrictNormalHom_surjective H α
    let wI : Ideal (𝓞 H) := Ideal.map (MulSemiringAction.toRingEquiv (H ≃ₐ[F] H) (𝓞 H) β).toRingHom w₀.asIdeal
    have hw_mem : ∀ (g : H ≃ₐ[F] H) (I : Ideal (𝓞 H)) (x : 𝓞 H),
        x ∈ Ideal.map (MulSemiringAction.toRingEquiv (H ≃ₐ[F] H) (𝓞 H) g).toRingHom I ↔ g⁻¹ • x ∈ I := fun g I x ↦ by
      rw [Ideal.mem_map_iff_of_surjective ((MulSemiringAction.toRingEquiv (H ≃ₐ[F] H) (𝓞 H) g).toRingHom)
        (MulSemiringAction.toRingEquiv (H ≃ₐ[F] H) (𝓞 H) g).surjective]
      exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun hx ↦ ⟨g⁻¹ • x, hx, by simp⟩⟩
    have hsmul_comm : ∀ (k : H ≃ₐ[K] H) (x : 𝓞 H), β⁻¹ • (k • x) = k • (β⁻¹ • x) := fun k x ↦
      Subtype.ext (AlgEquiv.congr_fun (mul_comm β⁻¹ (galIncl F K H k)) (x : H))
    have hβ_comm : ∀ (y : 𝓞 K), algebraMap (𝓞 K) (𝓞 H) ((π β)⁻¹ • y) = β⁻¹ • algebraMap (𝓞 K) (𝓞 H) y := fun y ↦ by
      rw [← map_inv π]; exact Subtype.ext (AlgEquiv.restrictNormal_commutes β⁻¹ K (y : K))
    have hw_lo : wI.LiesOver u.asIdeal := ⟨by
      rw [← hα, ← hw₀_under, ← hβ]; ext y; rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      change (π β)⁻¹ • y ∈ Ideal.under (𝓞 K) w₀_I ↔ y ∈ Ideal.under (𝓞 K) wI
      rw [Ideal.mem_comap, Ideal.mem_comap, hβ_comm, hw_mem]⟩
    let w : HeightOneSpectrum (𝓞 H) :=
      ⟨wI, Ideal.map_isPrime_of_equiv (MulSemiringAction.toRingEquiv (H ≃ₐ[F] H) (𝓞 H) β), Ideal.ne_bot_of_liesOver_of_ne_bot u.ne_bot wI⟩
    refine ⟨w, hw_lo, ?_, fun σ₀ hσ₀ x ↦ ?_⟩
    · ext k; refine ⟨fun hk z ↦ ?_, fun hk x ↦ ?_⟩
      · have h1 := hk (β • z); change k • (β • z) - β • z ∈ wI at h1; rw [hw_mem] at h1
        rwa [← show β⁻¹ • (k • (β • z) - β • z) = k • z - z by rw [smul_sub, hsmul_comm, inv_smul_smul]]
      · change k • x - x ∈ wI; rw [hw_mem, smul_sub, hsmul_comm]; exact hk (β⁻¹ • x)
    · have hcard_u : Nat.card (𝓞 K ⧸ u.asIdeal) = Nat.card (𝓞 K ⧸ u₀.asIdeal) := by
        rw [← Ideal.absNorm_eq_natCard, ← Ideal.absNorm_eq_natCard,
          hnorm u.asIdeal ((IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 K)).mpr ⟨u.isPrime, hu⟩),
          hnorm u₀.asIdeal ((IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 K)).mpr ⟨hu₀_max.isPrime, hu₀_lo⟩)]
      rw [← Ideal.over_def w.asIdeal u.asIdeal]; change σ₀ • x - x ^ Nat.card (𝓞 K ⧸ u.asIdeal) ∈ wI
      rw [hw_mem, smul_sub, smul_pow', hsmul_comm, hcard_u]
      simpa [Ideal.over_def w₀.asIdeal u₀.asIdeal] using hσ₀ (β⁻¹ • x)
  by_cases hIwK : IwK ≤ ρ.ker
  · have hmem_IuK : π σ ^ f₀ ∈ IuK := by
      rw [← qmk_eq_one_iff, QuotientGroup.mk_pow, ← hord, pow_orderOf_eq_one]
    obtain ⟨γ, hγ, hπγ⟩ := Subgroup.mem_map.mp (hIw_map.symm ▸ hmem_IuK)
    obtain ⟨τ, hτ_eq⟩ := hπ_ker ▸ show σ ^ f₀ * γ⁻¹ ∈ π.ker by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, hπγ, mul_inv_cancel]
    have hτ_frob : IsArithFrobAt (𝓞 K) τ w₀.asIdeal := fun x ↦ by
      have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
      have : Finite (𝓞 K ⧸ u₀.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient u₀.ne_bot
      let _ := Ideal.Quotient.field u₀.asIdeal
      have hcard_u₀ : Nat.card (𝓞 K ⧸ u₀.asIdeal) = Nat.card (𝓞 F ⧸ v.asIdeal) ^ f₀ := by
        rw [← Ideal.absNorm_eq_natCard u₀.asIdeal, ← Ideal.absNorm_eq_natCard v.asIdeal]
        exact hnorm u₀.asIdeal ((IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 K)).mpr ⟨hu₀_max.isPrime, hu₀_lo⟩)
      rw [← Ideal.over_def w₀.asIdeal u₀.asIdeal, hcard_u₀]; refine Ideal.Quotient.eq.mp ?_
      change Ideal.Quotient.mk w₀.asIdeal (τ • x) = Ideal.Quotient.mk w₀.asIdeal (x ^ (Nat.card (𝓞 F ⧸ v.asIdeal) ^ f₀))
      rw [show τ • x = (σ ^ f₀) • (γ⁻¹ • x) by rw [← mul_smul]; exact Subtype.ext (AlgEquiv.congr_fun hτ_eq (x : H)),
        pow_smul_frob F H σ w₀.asIdeal hσ f₀ (γ⁻¹ • x), (Ideal.over_def w₀.asIdeal v.asIdeal).symm,
        map_pow, Ideal.Quotient.eq.mpr (IwH.inv_mem hγ x)]
    have hLHS : ∏ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 K),
          ((1 : ℂ) - (New.Tower.toAlpogeHecke (galCharToHecke K H ρ) (galCharToHecke_isFiniteOrder K H ρ)).coeff Q * X ^ f₀) =
        ((1 : ℂ) - (ρ τ : ℂ) * X ^ f₀) ^ (IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 K)).card := by
      rw [Finset.prod_congr rfl fun Q hQ ↦ ?_, Finset.prod_const]
      have hQp := (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 K)).mp hQ
      have _ := hQp.2; obtain ⟨w, _, hwinert, hwfrob⟩ := hw_inert ⟨Q, hQp.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩ hQp.2
      have heq := New.Tower.galCharToHecke_coeff_eq ρ ⟨Q, hQp.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩ w (hwfrob τ hτ_frob)
      rw [hwinert, ite_eq_left_iff.mpr fun h ↦ absurd hIwK h] at heq; rw [show (New.Tower.toAlpogeHecke (galCharToHecke K H ρ)
        (galCharToHecke_isFiniteOrder K H ρ)).coeff Q = _ from rfl, show (New.Tower.toAlpogeHecke (galCharToHecke K H ρ)
        (galCharToHecke_isFiniteOrder K H ρ)).coeff Q = (New.Tower.toAlpogeHecke (New.Tower.galCharToHecke K H ρ)
        (New.Tower.galCharToHecke_isFiniteOrder K H ρ)).coeff _ from by congr 1, heq]
    let qK : (H ≃ₐ[K] H) →* H₀ := (qH.comp (galIncl F K H)).codRestrict H₀ fun k ↦ ⟨galIncl F K H k, ⟨k, rfl⟩, rfl⟩
    have hqK_ker : qK.ker = IwK := Subgroup.ext fun k ↦ by
      rw [MonoidHom.mem_ker, Subtype.ext_iff, OneMemClass.coe_one,
        show (qK k : A) = QuotientGroup.mk (galIncl F K H k) from rfl, qmk_eq_one_iff]
      rfl
    let eqK : (H ≃ₐ[K] H) ⧸ IwK ≃* H₀ := (QuotientGroup.quotientMulEquivOfEq hqK_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective qK fun ⟨_, _, ⟨k, rfl⟩, rfl⟩ ↦ ⟨k, rfl⟩)
    let φ : H₀ →* ℂˣ := (QuotientGroup.lift IwK ρ fun _ h ↦ hIwK h).comp eqK.symm.toMonoidHom
    have hφ_apply : ∀ k : H ≃ₐ[K] H, φ (qK k) = ρ k := fun k ↦ by
      rw [show qK k = eqK (QuotientGroup.mk k) from rfl]; simp [φ]
    let fib := Finset.univ.filter (fun ψ : (H ≃ₐ[F] H) →* ℂˣ ↦ ψ.comp (galIncl F K H) = ρ)
    have hRHS_split := Finset.prod_filter_mul_prod_filter_not fib (fun ψ ↦ IwH ≤ ψ.ker)
      fun ψ ↦ ((1 : ℂ) - (New.Tower.toAlpogeHecke (galCharToHecke F H ψ) (galCharToHecke_isFiniteOrder F H ψ)).coeff v.asIdeal * X)
    have hkill : (∏ ψ ∈ fib.filter (fun ψ ↦ ¬ IwH ≤ ψ.ker), ((1 : ℂ) - (New.Tower.toAlpogeHecke (galCharToHecke F H ψ)
        (galCharToHecke_isFiniteOrder F H ψ)).coeff v.asIdeal * X)) = 1 := Finset.prod_eq_one fun ψ hψ ↦ by
      have heq := New.Tower.galCharToHecke_coeff_eq ψ v w₀ hσ
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hψ).2] at heq
      rw [show (New.Tower.toAlpogeHecke (galCharToHecke F H ψ) (galCharToHecke_isFiniteOrder F H ψ)).coeff v.asIdeal =
        (New.Tower.toAlpogeHecke (New.Tower.galCharToHecke F H ψ) (New.Tower.galCharToHecke_isFiniteOrder F H ψ)).coeff v.asIdeal from by congr 1,
        heq, zero_mul, sub_zero]
    have hbij : (∏ ψ ∈ fib.filter (fun ψ ↦ IwH ≤ ψ.ker), ((1 : ℂ) - (New.Tower.toAlpogeHecke (galCharToHecke F H ψ)
        (galCharToHecke_isFiniteOrder F H ψ)).coeff v.asIdeal * X)) =
        ∏ ψb ∈ Finset.univ.filter (fun ψb : A →* ℂˣ ↦ ψb.comp H₀.subtype = φ), ((1 : ℂ) - (ψb xA : ℂ) * X) := by
      refine Finset.prod_bij (fun ψ hψ ↦ QuotientGroup.lift IwH ψ (Finset.mem_filter.mp hψ).2)
        (fun ψ hψ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          ext h
          rcases h with ⟨_, _, ⟨k, rfl⟩, rfl⟩
          change (QuotientGroup.lift IwH ψ (Finset.mem_filter.mp hψ).2
            (QuotientGroup.mk (galIncl F K H k)) : ℂ) = (φ (qK k) : ℂ)
          rw [QuotientGroup.lift_mk, hφ_apply k]
          exact congrArg Units.val (DFunLike.congr_fun (Finset.mem_filter.mp (Finset.mem_filter.mp hψ).1).2 k)⟩)
        (fun ψ₁ hψ₁ ψ₂ hψ₂ h ↦ by
          ext g
          have hq := DFunLike.congr_fun h (qH g)
          change QuotientGroup.lift IwH ψ₁ (Finset.mem_filter.mp hψ₁).2 (QuotientGroup.mk g) =
            QuotientGroup.lift IwH ψ₂ (Finset.mem_filter.mp hψ₂).2 (QuotientGroup.mk g) at hq
          rw [QuotientGroup.lift_mk, QuotientGroup.lift_mk] at hq
          exact congrArg Units.val hq)
        (fun ψb hψb ↦ ⟨ψb.comp qH, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          ext k
          change (ψb (qK k : A) : ℂ) = (ρ k : ℂ)
          rw [← hφ_apply k]
          exact congrArg Units.val (DFunLike.congr_fun (Finset.mem_filter.mp hψb).2 (qK k))⟩,
          fun g hg ↦ by change ψb (qH g) = 1; rw [show qH g = 1 from (qmk_eq_one_iff IwH g).mpr hg, map_one]⟩,
          DFunLike.ext _ _ fun a ↦ by obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a; rfl⟩)
        fun ψ hψ ↦ by
          have heq := New.Tower.galCharToHecke_coeff_eq ψ v w₀ hσ
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hψ).2 h] at heq
          rw [show (New.Tower.toAlpogeHecke (galCharToHecke F H ψ) (galCharToHecke_isFiniteOrder F H ψ)).coeff v.asIdeal =
            (New.Tower.toAlpogeHecke (New.Tower.galCharToHecke F H ψ) (New.Tower.galCharToHecke_isFiniteOrder F H ψ)).coeff v.asIdeal from by congr 1,
            heq]; rfl
    have hprod_A := prod_one_sub_charEval_mul_tower H₀ φ xA X
    simp only [hordA, hcard_idx] at hprod_A
    rw [show (⟨xA ^ f₀, (qmk_eq_one_iff H₀ _).mp (by rw [QuotientGroup.mk_pow, ← hordA, pow_orderOf_eq_one])⟩ : H₀) = qK τ from
      Subtype.ext (by change qH (σ ^ f₀) = qH (galIncl F K H τ); rw [hτ_eq, map_mul, map_inv, show qH γ = 1 from (qmk_eq_one_iff IwH γ).mpr hγ, inv_one, mul_one]),
      hφ_apply τ] at hprod_A
    rw [hLHS, ← hRHS_split, hkill, mul_one, hbij, hprod_A]
  · have hLHS_1 : (∏ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 K),
        ((1 : ℂ) - (New.Tower.toAlpogeHecke (galCharToHecke K H ρ) (galCharToHecke_isFiniteOrder K H ρ)).coeff Q * X ^ f₀)) = 1 :=
      Finset.prod_eq_one fun Q hQ ↦ by
        have hQp := (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 K)).mp hQ
        have _ := hQp.2; obtain ⟨w, _, hwinert, _⟩ := hw_inert ⟨Q, hQp.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩ hQp.2
        obtain ⟨σw, hσw⟩ := exists_isArithFrobAt K w.asIdeal w.ne_bot
        have heq := New.Tower.galCharToHecke_coeff_eq ρ ⟨Q, hQp.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩ w hσw
        rw [hwinert, ite_eq_right_iff.mpr fun h ↦ absurd h hIwK] at heq
        rw [show (New.Tower.toAlpogeHecke (galCharToHecke K H ρ) (galCharToHecke_isFiniteOrder K H ρ)).coeff Q =
          (New.Tower.toAlpogeHecke (New.Tower.galCharToHecke K H ρ) (New.Tower.galCharToHecke_isFiniteOrder K H ρ)).coeff _ from by congr 1,
          heq, zero_mul, sub_zero]
    have hRHS_1 : (∏ ψ ∈ Finset.univ.filter (fun ψ : (H ≃ₐ[F] H) →* ℂˣ ↦ ψ.comp (galIncl F K H) = ρ),
        ((1 : ℂ) - (New.Tower.toAlpogeHecke (galCharToHecke F H ψ) (galCharToHecke_isFiniteOrder F H ψ)).coeff v.asIdeal * X)) = 1 :=
      Finset.prod_eq_one fun ψ hψ ↦ by
        have hnot : ¬ IwH ≤ ψ.ker := fun hle ↦ hIwK fun k hk ↦ by
          have hmem : galIncl F K H k ∈ IwH := fun x ↦ hk x
          have hker := hle hmem
          rw [MonoidHom.mem_ker] at hker ⊢
          rw [← DFunLike.congr_fun (Finset.mem_filter.mp hψ).2 k]
          exact hker
        have heq := New.Tower.galCharToHecke_coeff_eq ψ v w₀ hσ
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at heq
        rw [show (New.Tower.toAlpogeHecke (galCharToHecke F H ψ) (galCharToHecke_isFiniteOrder F H ψ)).coeff v.asIdeal =
          (New.Tower.toAlpogeHecke (New.Tower.galCharToHecke F H ψ) (New.Tower.galCharToHecke_isFiniteOrder F H ψ)).coeff v.asIdeal from by congr 1,
          heq, zero_mul, sub_zero]
    rw [hLHS_1, hRHS_1]

end Lib.BrumerStark.ClassNumber
