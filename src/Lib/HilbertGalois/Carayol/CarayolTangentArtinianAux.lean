module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsLocalRing

namespace Lib.HilbertGalois.Carayol

lemma carayol_artinian_nilradical_pow {S₁ : Type} [CommRing S₁] [IsArtinianRing S₁] :
    ∃ n : ℕ, 2 ≤ n ∧ nilradical S₁ ^ n = ⊥ := by
  obtain ⟨m, hm⟩ := IsArtinianRing.isNilpotent_nilradical S₁
  rw [Ideal.zero_eq_bot] at hm
  exact ⟨max m 2, le_max_right _ _, le_bot_iff.mp (hm ▸ Ideal.pow_le_pow_right (le_max_left m 2))⟩

private noncomputable def carayolArtinianAlgHomEquivMaxSpec {k : Type} [Field k] [IsAlgClosed k]
    {S₁ : Type} [CommRing S₁] [Algebra k S₁] [Module.Finite k S₁] :
    (S₁ →ₐ[k] k) ≃ MaximalSpectrum S₁ where
  toFun φ := ⟨RingHom.ker φ.toRingHom, RingHom.ker_isMaximal_of_surjective φ.toRingHom
    fun c ↦ ⟨algebraMap k S₁ c, AlgHom.commutes φ c⟩⟩
  invFun I := by
    have _ : I.asIdeal.IsMaximal := I.isMaximal
    let _ : Field (S₁ ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
    have _ : Module.Finite k (S₁ ⧸ I.asIdeal) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ k I.asIdeal).toLinearMap
        Ideal.Quotient.mk_surjective
    let eI : (S₁ ⧸ I.asIdeal) ≃ₐ[k] k :=
      AlgEquiv.symm <| AlgEquiv.ofBijective (Algebra.ofId k (S₁ ⧸ I.asIdeal))
        IsAlgClosed.algebraMap_bijective_of_isIntegral
    exact eI.toAlgHom.comp (Ideal.Quotient.mkₐ k I.asIdeal)
  left_inv φ := by
    ext x
    let I : MaximalSpectrum S₁ := ⟨RingHom.ker φ.toRingHom, RingHom.ker_isMaximal_of_surjective φ.toRingHom
      fun c ↦ ⟨algebraMap k S₁ c, AlgHom.commutes φ c⟩⟩
    have _ : I.asIdeal.IsMaximal := I.isMaximal
    let _ : Field (S₁ ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
    have _ : Module.Finite k (S₁ ⧸ I.asIdeal) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ k I.asIdeal).toLinearMap
        Ideal.Quotient.mk_surjective
    let eI : (S₁ ⧸ I.asIdeal) ≃ₐ[k] k :=
      AlgEquiv.symm <| AlgEquiv.ofBijective (Algebra.ofId k (S₁ ⧸ I.asIdeal))
        IsAlgClosed.algebraMap_bijective_of_isIntegral
    have hy : Ideal.Quotient.mkₐ k I.asIdeal x = algebraMap k (S₁ ⧸ I.asIdeal) (φ x) := by
      rw [← AlgHom.commutes (Ideal.Quotient.mkₐ k I.asIdeal) (φ x)]
      simp only [Ideal.Quotient.mkₐ_eq_mk]
      apply Ideal.Quotient.eq.mpr
      change x - algebraMap k S₁ (φ x) ∈ RingHom.ker φ.toRingHom
      simp
    rw [AlgHom.comp_apply, hy]
    exact AlgHom.commutes eI.toAlgHom (φ x)
  right_inv I := by
    ext x
    have _ : I.asIdeal.IsMaximal := I.isMaximal
    let _ : Field (S₁ ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
    have _ : Module.Finite k (S₁ ⧸ I.asIdeal) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ k I.asIdeal).toLinearMap
        Ideal.Quotient.mk_surjective
    let eI : (S₁ ⧸ I.asIdeal) ≃ₐ[k] k :=
      AlgEquiv.symm <| AlgEquiv.ofBijective (Algebra.ofId k (S₁ ⧸ I.asIdeal))
        IsAlgClosed.algebraMap_bijective_of_isIntegral
    change eI (Ideal.Quotient.mkₐ k I.asIdeal x) = 0 ↔ x ∈ I.asIdeal
    rw [EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]

lemma carayol_artinian_quot_local {k : Type} [Field k]
    {S₁ : Type} [CommRing S₁] [Algebra k S₁]
    (o₀ : S₁ →ₐ[k] k) {n : ℕ} (hn_ge2 : 2 ≤ n) :
    let I₀ : Ideal S₁ := RingHom.ker o₀.toRingHom
    let B := S₁ ⧸ I₀ ^ n
    let q_B : S₁ →ₐ[k] B := Ideal.Quotient.mkₐ k (I₀ ^ n)
    ∃ hB : IsLocalRing B,
      @IsLocalRing.maximalIdeal B _ hB = Ideal.map q_B.toRingHom I₀ ∧
      (@IsLocalRing.maximalIdeal B _ hB) ^ n = ⊥ := by
  intro I₀ B q_B
  have hI₀_max : I₀.IsMaximal := RingHom.ker_isMaximal_of_surjective o₀.toRingHom
    fun c ↦ ⟨algebraMap k S₁ c, AlgHom.commutes o₀ c⟩
  let π₀ : B →ₐ[k] k :=
    Ideal.Quotient.liftₐ (I₀ ^ n) o₀ (fun _ ha ↦ Ideal.pow_le_self (n := n) (by omega) ha)
  have hπ₀_ker : RingHom.ker π₀.toRingHom = Ideal.map q_B.toRingHom I₀ := by
    have hcomp : π₀.comp q_B = o₀ := Ideal.Quotient.liftₐ_comp _ _ _
    apply le_antisymm
    · intro b hb
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
      have hx0 : o₀ x = 0 := by
        change π₀ (q_B x) = 0 at hb
        rwa [← AlgHom.comp_apply, hcomp] at hb
      exact Ideal.mem_map_of_mem _ hx0
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      change π₀ (q_B x) = 0
      rw [← AlgHom.comp_apply, hcomp]
      exact hx
  have hmap_max : (Ideal.map q_B.toRingHom I₀).IsMaximal := by
    rw [← hπ₀_ker]
    exact RingHom.ker_isMaximal_of_surjective π₀.toRingHom
      fun c ↦ ⟨algebraMap k B c, AlgHom.commutes π₀ c⟩
  have hB_local : IsLocalRing B := by
    have h_max_B : ∀ J : Ideal B, J.IsMaximal → J = Ideal.map q_B.toRingHom I₀ := by
      intro J hJ
      let K := J.comap q_B.toRingHom
      have hK_max : K.IsMaximal :=
        Ideal.comap_isMaximal_of_surjective q_B.toRingHom Ideal.Quotient.mk_surjective
      have hI₀n_le : I₀ ^ n ≤ K := fun x hx ↦ by
        change q_B x ∈ J
        rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact J.zero_mem
      have hI₀_le : I₀ ≤ K := hK_max.isPrime.le_of_pow_le hI₀n_le
      have hK_eq : K = I₀ := (hI₀_max.eq_of_le hK_max.ne_top hI₀_le).symm
      have h_mc := (Ideal.map_comap_of_surjective q_B.toRingHom Ideal.Quotient.mk_surjective J).symm
      rwa [show J.comap q_B.toRingHom = I₀ from hK_eq] at h_mc
    exact IsLocalRing.of_unique_max_ideal ⟨Ideal.map q_B.toRingHom I₀, hmap_max,
      fun J hJ ↦ h_max_B J hJ⟩
  have hm_B_eq_map : @IsLocalRing.maximalIdeal B _ hB_local = Ideal.map q_B.toRingHom I₀ :=
    (@IsLocalRing.eq_maximalIdeal B _ hB_local _ hmap_max).symm
  have hm_B_pow_n : (@IsLocalRing.maximalIdeal B _ hB_local) ^ n = ⊥ := by
    rw [hm_B_eq_map, ← Ideal.map_pow, eq_bot_iff]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨a, ha, rfl⟩ := hy; exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
    | zero => rfl
    | add a b _ _ ha hb => exact Submodule.add_mem ⊥ ha hb
    | smul r a _ ha => exact Submodule.smul_mem ⊥ r ha
  exact ⟨hB_local, hm_B_eq_map, hm_B_pow_n⟩

lemma carayol_artinian_finrank_and_lift {k : Type} [Field k] [IsAlgClosed k]
    {S₁ : Type} [CommRing S₁] [Algebra k S₁] [Module.Finite k S₁]
    (o₀ : S₁ →ₐ[k] k)
    (tr : (S₁ →ₐ[k] k) → (S₁ ≃ₐ[k] S₁))
    (htr : ∀ t : S₁ →ₐ[k] k, o₀.comp (tr t).toAlgHom = t)
    {n : ℕ} (hn_ge2 : 2 ≤ n) (hn : nilradical S₁ ^ n = ⊥) :
    let I₀ : Ideal S₁ := RingHom.ker o₀.toRingHom
    let B := S₁ ⧸ I₀ ^ n
    let q_B : S₁ →ₐ[k] B := Ideal.Quotient.mkₐ k (I₀ ^ n)
    Module.finrank k S₁ = Module.finrank k B * Nat.card (S₁ →ₐ[k] k) ∧
    ∀ {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C] (ψ : S₁ →ₐ[k] C),
      ((IsLocalRing.residue C).comp ψ.toRingHom =
        (algebraMap k (IsLocalRing.ResidueField C)).comp o₀.toRingHom) →
      ∃! ψ_B : B →ₐ[k] C, ψ_B.comp q_B = ψ := by
  intro I₀ B q_B
  have _ : IsArtinianRing S₁ := isArtinian_of_tower k inferInstance
  have hI₀_max : I₀.IsMaximal := RingHom.ker_isMaximal_of_surjective o₀.toRingHom
    fun c ↦ ⟨algebraMap k S₁ c, AlgHom.commutes o₀ c⟩
  let m₀ : MaximalSpectrum S₁ := ⟨I₀, hI₀_max⟩
  let e_pts : (S₁ →ₐ[k] k) ≃ MaximalSpectrum S₁ := carayolArtinianAlgHomEquivMaxSpec
  let e_pi : S₁ ≃ₐ[k] (∀ I : MaximalSpectrum S₁, S₁ ⧸ I.asIdeal ^ n) :=
    (AlgEquiv.symm (AlgEquiv.quotientBot k S₁)).trans
      ((Ideal.quotientEquivAlgOfEq k hn.symm).trans
        (AlgEquiv.ofRingEquiv (f := (IsArtinianRing.quotNilradicalPowEquivPi S₁ n).toRingEquiv)
          fun _ ↦ rfl))
  have hm_B_eq : ∀ I : MaximalSpectrum S₁,
      Module.finrank k (S₁ ⧸ I.asIdeal ^ n) = Module.finrank k B := by
    intro I
    let t := e_pts.symm I
    have ht_ker : I.asIdeal = RingHom.ker t.toRingHom :=
      (congrArg MaximalSpectrum.asIdeal (e_pts.apply_symm_apply I)).symm
    have h_map_ker : Ideal.map (tr t).toRingHom I.asIdeal = I₀ := by
      rw [ht_ker]; ext x
      constructor
      · intro hx
        induction hx using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨a, ha, rfl⟩ := hy
          have h1 : o₀ (tr t a) = t a := AlgHom.congr_fun (htr t) a
          change o₀ (tr t a) = 0
          rw [h1]; exact ha
        | zero => exact I₀.zero_mem
        | add a b _ _ ha hb => exact I₀.add_mem ha hb
        | smul r a _ ha => exact I₀.mul_mem_left r ha
      · intro hx
        have h1 : t ((tr t).symm x) = 0 := by
          rw [← AlgHom.congr_fun (htr t) ((tr t).symm x)]
          change o₀ (tr t ((tr t).symm x)) = 0
          rw [AlgEquiv.apply_symm_apply]
          exact hx
        rw [← (tr t).apply_symm_apply x]
        exact Ideal.mem_map_of_mem _ h1
    have h_pow_map : Ideal.map (tr t).toRingHom (I.asIdeal ^ n) = I₀ ^ n := by
      rw [Ideal.map_pow, h_map_ker]
    let e_pow_k : (S₁ ⧸ I.asIdeal ^ n) ≃ₐ[k] B :=
      Ideal.quotientEquivAlg (I.asIdeal ^ n) (I₀ ^ n) (tr t) h_pow_map.symm
    exact e_pow_k.toLinearEquiv.finrank_eq
  have h_finrank_S1 : Module.finrank k S₁ = Module.finrank k B * Nat.card (S₁ →ₐ[k] k) := by
    have _ : Fintype (MaximalSpectrum S₁) := Fintype.ofFinite (MaximalSpectrum S₁)
    rw [e_pi.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
    simp only [hm_B_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card, ← Nat.card_congr e_pts, mul_comm]
  refine ⟨h_finrank_S1, fun {C} _ _ _ ψ hψ ↦ ?_⟩
  have he_pi_apply (x : S₁) (I : MaximalSpectrum S₁) :
      e_pi x I = Ideal.Quotient.mk (I.asIdeal ^ n) x := rfl
  classical
  let e₀ : S₁ := e_pi.symm (fun I ↦ if I = m₀ then 1 else 0)
  have he₀_sub : 1 - e₀ ∈ I₀ := by
    have h1 : e_pi (1 - e₀) m₀ = 0 := by simp [e₀]
    rw [he_pi_apply] at h1
    exact Ideal.pow_le_self (n := n) (by omega) (Ideal.Quotient.eq_zero_iff_mem.mp h1)
  have he₀_mul (x : S₁) (hx : x ∈ I₀ ^ n) : e₀ * x = 0 := by
    apply e_pi.injective
    rw [map_mul, map_zero]
    ext I
    by_cases hI : I = m₀
    · subst hI
      have hx0 : e_pi x m₀ = 0 := by
        rw [he_pi_apply]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
      simp [hx0]
    · simp [e₀, hI]
  have he₀_unit : IsUnit (ψ e₀) := by
    have hsub_mem : ψ (1 - e₀) ∈ IsLocalRing.maximalIdeal C := by
      rw [← IsLocalRing.ker_residue, RingHom.mem_ker]
      have h1 := RingHom.congr_fun hψ (1 - e₀)
      change IsLocalRing.residue C (ψ (1 - e₀)) =
        algebraMap k (IsLocalRing.ResidueField C) (o₀ (1 - e₀)) at h1
      rw [h1, show o₀ (1 - e₀) = 0 from he₀_sub, map_zero]
    have h_eq : ψ e₀ = 1 - ψ (1 - e₀) := by rw [map_sub, map_one]; ring
    rw [h_eq]
    exact IsLocalRing.notMem_maximalIdeal.mp (fun h_mem ↦
      (IsLocalRing.maximalIdeal.isMaximal C).ne_top ((Ideal.eq_top_iff_one _).mpr <| by
        simpa using (IsLocalRing.maximalIdeal C).add_mem h_mem hsub_mem))
  have hψ_ker : I₀ ^ n ≤ RingHom.ker ψ.toRingHom := fun x hx ↦ by
    have hmul : ψ x * ψ e₀ = 0 := by rw [← map_mul, mul_comm, he₀_mul x hx, map_zero]
    exact he₀_unit.mul_left_eq_zero.mp hmul
  refine ⟨Ideal.Quotient.liftₐ (I₀ ^ n) ψ hψ_ker, Ideal.Quotient.liftₐ_comp _ _ _, ?_⟩
  intro ψ_B hcomp
  ext b
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact (AlgHom.congr_fun hcomp x).trans
    (AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp (I₀ ^ n) ψ hψ_ker) x).symm

end Lib.HilbertGalois.Carayol
