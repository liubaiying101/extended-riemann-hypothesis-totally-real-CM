module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Lib.HilbertGalois.Carayol.CarayolTangentArtinianAux
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsLocalRing

namespace Lib.HilbertGalois.Carayol

lemma carayol_artinian_local_factor {k : Type} [Field k] [IsAlgClosed k]
    {S₁ : Type} [CommRing S₁] [Algebra k S₁] [Module.Finite k S₁]
    (o₀ : S₁ →ₐ[k] k)
    (tr : (S₁ →ₐ[k] k) → (S₁ ≃ₐ[k] S₁))
    (htr : ∀ t : S₁ →ₐ[k] k, o₀.comp (tr t).toAlgHom = t)
    (y_L : S₁ →ₐ[k] TrivSqZeroExt k k)
    (hy_L_fst : (TrivSqZeroExt.fstHom k k k).comp y_L = o₀)
    (hy_L_ne : y_L ≠ (Algebra.ofId k (TrivSqZeroExt k k)).comp o₀)
    (htan_le : ∀ ψ₁ ψ₂ : S₁ →ₐ[k] TrivSqZeroExt k k,
      (TrivSqZeroExt.fstHom k k k).comp ψ₁ = o₀ →
      (TrivSqZeroExt.fstHom k k k).comp ψ₂ = o₀ →
      ψ₂ ≠ (Algebra.ofId k (TrivSqZeroExt k k)).comp o₀ →
      ∃ c : k, ∀ x : S₁, (ψ₁ x).snd = c * (ψ₂ x).snd) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (_ : IsLocalRing B)
      (q_B : S₁ →ₐ[k] B)
      (_e_lift : ∀ {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C]
        (ψ : S₁ →ₐ[k] C),
        ((IsLocalRing.residue C).comp ψ.toRingHom =
          (algebraMap k (IsLocalRing.ResidueField C)).comp o₀.toRingHom) →
        ∃! ψ_B : B →ₐ[k] C, ψ_B.comp q_B = ψ)
      (s : B →ₐ[k] TrivSqZeroExt k k) (τ : B) (N : ℕ),
      Module.finrank k S₁ = N * Nat.card (S₁ →ₐ[k] k) ∧
      (s τ).fst = 0 ∧ (s τ).snd ≠ 0 ∧ τ ^ N = 0 ∧
      (∀ b : B, (s b).fst = 0 → τ ∣ b) ∧ s.comp q_B = y_L := by
  have _ : IsArtinianRing S₁ := isArtinian_of_tower k inferInstance
  obtain ⟨n, hn_ge2, hn⟩ := carayol_artinian_nilradical_pow (S₁ := S₁)
  let I₀ : Ideal S₁ := RingHom.ker o₀.toRingHom
  let B := S₁ ⧸ I₀ ^ n
  let q_B : S₁ →ₐ[k] B := Ideal.Quotient.mkₐ k (I₀ ^ n)
  obtain ⟨hB_local, hm_B_eq_map₀, hm_B_pow_n₀⟩ := carayol_artinian_quot_local o₀ hn_ge2
  obtain ⟨h_finrank_S1, h_lift⟩ := carayol_artinian_finrank_and_lift o₀ tr htr hn_ge2 hn
  let m_B := IsLocalRing.maximalIdeal B
  have hm_B_eq_map : m_B = Ideal.map q_B.toRingHom I₀ := hm_B_eq_map₀
  have hm_B_pow_n : m_B ^ n = ⊥ := hm_B_pow_n₀
  have hy_L_ker : I₀ ^ n ≤ RingHom.ker y_L.toRingHom := by
    have hI_le : I₀ ≤ RingHom.ker ((TrivSqZeroExt.fstHom k k k).comp y_L).toRingHom := by
      rw [hy_L_fst]
    have h_sq_le : I₀ ^ 2 ≤ RingHom.ker y_L.toRingHom := by
      rw [pow_two, Ideal.mul_le]
      intro a ha b hb
      have ha0 : (y_L a).fst = 0 := hI_le ha
      have hb0 : (y_L b).fst = 0 := hI_le hb
      change y_L (a * b) = 0
      rw [map_mul]
      ext <;> simp [ha0, hb0]
    exact le_trans (Ideal.pow_le_pow_right hn_ge2) h_sq_le
  let s : B →ₐ[k] TrivSqZeroExt k k := Ideal.Quotient.liftₐ (I₀ ^ n) y_L hy_L_ker
  have hs_comp : s.comp q_B = y_L := Ideal.Quotient.liftₐ_comp _ _ _
  have hs_fst : ∀ b : B, (s b).fst = 0 ↔ b ∈ m_B := by
    intro b
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
    change (y_L x).fst = 0 ↔ q_B x ∈ m_B
    have h1 : (y_L x).fst = o₀ x := AlgHom.congr_fun hy_L_fst x
    rw [h1, hm_B_eq_map]
    constructor
    · intro hx; exact Ideal.mem_map_of_mem _ hx
    · intro hx
      rw [Ideal.Quotient.mkₐ_eq_mk] at hx
      change x ∈ Ideal.comap (Ideal.Quotient.mk (I₀ ^ n)) (Ideal.map (Ideal.Quotient.mk (I₀ ^ n)) I₀) at hx
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at hx
      rcases Submodule.mem_sup.mp hx with ⟨a, ha, y, hy, hay⟩
      rw [← hay]
      exact I₀.add_mem ha (Ideal.pow_le_self (n := n) (by omega)
        (Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp hy)))
  have hs_ne : ∃ x ∈ m_B, (s x).snd ≠ 0 := by
    by_contra h_all
    push Not at h_all
    apply hy_L_ne
    ext x
    · exact AlgHom.congr_fun hy_L_fst x
    · have hx_sub : x - algebraMap k S₁ (o₀ x) ∈ I₀ := by simp [I₀]
      have hq_mem : q_B (x - algebraMap k S₁ (o₀ x)) ∈ m_B :=
        hm_B_eq_map ▸ Ideal.mem_map_of_mem _ hx_sub
      have h0 := h_all _ hq_mem
      rw [map_sub, AlgHom.commutes q_B, map_sub, AlgHom.commutes s, ← AlgHom.comp_apply, hs_comp] at h0
      simpa [sub_eq_zero] using h0
  obtain ⟨τ₀, hτ₀_mem, hτ₀_snd⟩ := hs_ne
  have hm_B_principal : m_B = Ideal.span {τ₀} := by
    have h_step : m_B ≤ Ideal.span {τ₀} ⊔ m_B ^ 2 := by
      intro u hu
      by_contra hu_not
      let V₁ : Submodule k B := (Ideal.span {τ₀} ⊔ m_B ^ 2).restrictScalars k
      have hq_u : V₁.mkQ u ≠ 0 := fun h ↦ hu_not ((Submodule.Quotient.mk_eq_zero V₁).mp h)
      have _ : Module.Finite k B :=
        Module.Finite.of_surjective q_B.toLinearMap Ideal.Quotient.mk_surjective
      let bV := Module.finBasis k (B ⧸ V₁)
      have hi₀ : ∃ i₀, bV.repr (V₁.mkQ u) i₀ ≠ 0 := by
        by_contra h_all
        push Not at h_all
        apply hq_u
        rw [← bV.sum_repr (V₁.mkQ u)]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [show (bV.repr (V₁.mkQ u)) i = 0 from h_all i, zero_smul]
      obtain ⟨i₀, hi₀⟩ := hi₀
      let δ_u : B →ₗ[k] k := (bV.coord i₀).comp V₁.mkQ
      have hδ_u : δ_u u ≠ 0 := hi₀
      have hδ_kill : ∀ x ∈ Ideal.span {τ₀} ⊔ m_B ^ 2, δ_u x = 0 := fun x hx ↦ by
        have hxV : x ∈ V₁ := hx
        simp [δ_u, (Submodule.Quotient.mk_eq_zero V₁).mpr hxV]
      have hδ_τ₀ : δ_u τ₀ = 0 := hδ_kill τ₀ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self τ₀))
      have hδ_sq : ∀ x ∈ m_B ^ 2, δ_u x = 0 := fun x hx ↦ hδ_kill x (Ideal.mem_sup_right hx)
      let π_B : B →ₐ[k] k :=
        { toFun := fun b ↦ (s b).fst
          map_one' := by simp [TrivSqZeroExt.fst_one]
          map_mul' := fun x y ↦ by simp [TrivSqZeroExt.fst_mul]
          map_zero' := by simp [TrivSqZeroExt.fst_zero]
          map_add' := fun x y ↦ by simp [TrivSqZeroExt.fst_add]
          commutes' := fun c ↦ by simp [TrivSqZeroExt.algebraMap_eq_inl] }
      have hπ_sub_mem (b : B) : b - algebraMap k B (π_B b) ∈ m_B := by
        rw [← hs_fst]; simp [π_B, TrivSqZeroExt.algebraMap_eq_inl]
      let ψ₁ : B →ₐ[k] TrivSqZeroExt k k :=
        { toFun := fun b ↦ TrivSqZeroExt.inl (π_B b) +
            TrivSqZeroExt.inr (δ_u (b - algebraMap k B (π_B b)))
          map_one' := by
            apply TrivSqZeroExt.ext (by simp)
            simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, zero_add,
              TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_one]
            change δ_u (1 - algebraMap k B (π_B 1)) = 0
            simp [π_B, TrivSqZeroExt.fst_one]
          map_mul' := fun x y ↦ by
            apply TrivSqZeroExt.ext (by simp)
            simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, zero_add,
              TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
              TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, smul_eq_mul, op_smul_eq_smul]
            change δ_u (x * y - algebraMap k B (π_B (x * y))) =
              π_B x * δ_u (y - algebraMap k B (π_B y)) + π_B y * δ_u (x - algebraMap k B (π_B x))
            have hx_m := hπ_sub_mem x
            have hy_m := hπ_sub_mem y
            have hmul_sq : (x - algebraMap k B (π_B x)) * (y - algebraMap k B (π_B y)) ∈ m_B ^ 2 := by
              rw [pow_two]; exact Ideal.mul_mem_mul hx_m hy_m
            have hmul0 := hδ_sq _ hmul_sq
            have hid : x * y - algebraMap k B (π_B (x * y)) =
                (x - algebraMap k B (π_B x)) * (y - algebraMap k B (π_B y)) +
                π_B x • (y - algebraMap k B (π_B y)) + π_B y • (x - algebraMap k B (π_B x)) := by
              simp only [map_mul, Algebra.smul_def]; ring
            rw [hid, map_add, map_add, hmul0, zero_add, map_smul, map_smul]; rfl
          map_zero' := by
            apply TrivSqZeroExt.ext (by simp)
            simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, zero_add,
              TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero]
            change δ_u (0 - algebraMap k B (π_B 0)) = 0
            rw [map_zero, map_zero, sub_zero, map_zero]
          map_add' := fun x y ↦ by
            apply TrivSqZeroExt.ext (by simp)
            simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, zero_add, TrivSqZeroExt.snd_inr]
            change δ_u ((x + y) - algebraMap k B (π_B (x + y))) = _
            rw [map_add, map_add, show x + y - (algebraMap k B (π_B x) + algebraMap k B (π_B y)) =
              (x - algebraMap k B (π_B x)) + (y - algebraMap k B (π_B y)) from by abel, map_add]
          commutes' := fun c ↦ by
            apply TrivSqZeroExt.ext (by simp [TrivSqZeroExt.algebraMap_eq_inl])
            simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, zero_add,
              TrivSqZeroExt.snd_inr, TrivSqZeroExt.algebraMap_eq_inl]
            change δ_u (algebraMap k B c - algebraMap k B (π_B (algebraMap k B c))) = 0
            simp [π_B, AlgHom.commutes] }
      have hψ₁_fst : (TrivSqZeroExt.fstHom k k k).comp (ψ₁.comp q_B) = o₀ := by
        ext x
        change (TrivSqZeroExt.inl (π_B (q_B x)) + TrivSqZeroExt.inr (δ_u (q_B x - algebraMap k B (π_B (q_B x))))).fst = o₀ x
        rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
        change (s (q_B x)).fst = o₀ x
        rw [← AlgHom.comp_apply, hs_comp]
        exact AlgHom.congr_fun hy_L_fst x
      obtain ⟨c, hc⟩ := htan_le (ψ₁.comp q_B) y_L hψ₁_fst hy_L_fst hy_L_ne
      have hc_eq (b : B) : (ψ₁ b).snd = c * (s b).snd := by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
        have h1 := hc x
        rw [← hs_comp] at h1
        exact h1
      have h0 : c = 0 := by
        have hτ := hc_eq τ₀
        have hπ0 : π_B τ₀ = 0 := (hs_fst τ₀).mpr hτ₀_mem
        have hψτ : (ψ₁ τ₀).snd = 0 := by
          change (TrivSqZeroExt.inl (π_B τ₀) + TrivSqZeroExt.inr (δ_u (τ₀ - algebraMap k B (π_B τ₀)))).snd = 0
          rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, zero_add, TrivSqZeroExt.snd_inr,
            hπ0, map_zero, sub_zero]
          exact hδ_τ₀
        rw [hψτ] at hτ
        exact (mul_eq_zero.mp hτ.symm).resolve_right hτ₀_snd
      have hu_snd := hc_eq u
      have hπu : π_B u = 0 := (hs_fst u).mpr hu
      have hψu : (ψ₁ u).snd = δ_u u := by
        change (TrivSqZeroExt.inl (π_B u) + TrivSqZeroExt.inr (δ_u (u - algebraMap k B (π_B u)))).snd = δ_u u
        rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, zero_add, TrivSqZeroExt.snd_inr,
          hπu, map_zero, sub_zero]
      rw [hψu, h0, zero_mul] at hu_snd
      exact hδ_u hu_snd
    have h_iter : ∀ r : ℕ, 1 ≤ r → m_B ≤ Ideal.span {τ₀} ⊔ m_B ^ r := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base => simp
      | succ j hj ih =>
        refine le_trans ih ?_
        rw [sup_le_iff]
        refine ⟨le_sup_left, ?_⟩
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        rw [pow_succ, pow_succ]
        calc m_B ^ j' * m_B ≤ m_B ^ j' * (Ideal.span {τ₀} ⊔ m_B ^ 2) :=
              Ideal.mul_mono_right h_step
          _ = m_B ^ j' * Ideal.span {τ₀} ⊔ m_B ^ j' * m_B ^ 2 := Ideal.mul_sup _ _ _
          _ ≤ Ideal.span {τ₀} ⊔ m_B ^ j' * m_B * m_B :=
              sup_le (le_sup_of_le_left (Ideal.mul_le_right (I := m_B ^ j') (J := Ideal.span {τ₀})))
                (by rw [pow_two, ← mul_assoc]; exact le_sup_right)
    have hm_le : m_B ≤ Ideal.span {τ₀} := by
      have h := h_iter n (by omega)
      rwa [hm_B_pow_n, sup_bot_eq] at h
    exact le_antisymm hm_le ((Ideal.span_singleton_le_iff_mem _).mpr hτ₀_mem)
  have h_ex_pow : ∃ r : ℕ, τ₀ ^ r = 0 := ⟨n, by
    rw [← Ideal.mem_bot, ← hm_B_pow_n]
    exact Ideal.pow_mem_pow hτ₀_mem n⟩
  classical
  let N := Nat.find h_ex_pow
  have hτ_pow : τ₀ ^ N = 0 := Nat.find_spec h_ex_pow
  have hN_ge2 : 2 ≤ N := by
    by_contra hlt
    have hle : N ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · rw [h0, pow_zero] at hτ_pow
      exact one_ne_zero hτ_pow
    · rw [h1, pow_one] at hτ_pow
      exact hτ₀_snd (by simp [hτ_pow])
  have hτ_prev : τ₀ ^ (N - 1) ≠ 0 := Nat.find_min h_ex_pow (by omega)
  let powBasis_fn : Fin N → B := fun j ↦ τ₀ ^ (j : ℕ)
  have h_li : LinearIndependent k powBasis_fn := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    by_contra h_ne
    push Not at h_ne
    have h_ex : ∃ j : Fin N, c j ≠ 0 := h_ne
    let j₀ := (Finset.univ.filter fun j : Fin N ↦ c j ≠ 0).min'
      (let ⟨j, hj⟩ := h_ex; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
    have hj₀_ne : c j₀ ≠ 0 := by
      have hm := Finset.min'_mem (Finset.univ.filter fun j : Fin N ↦ c j ≠ 0)
        (let ⟨j, hj⟩ := h_ex; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
      exact (Finset.mem_filter.mp hm).2
    have hj₀_min : ∀ j : Fin N, j < j₀ → c j = 0 := fun j hj ↦ by
      by_contra hcj
      exact absurd (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩))
        (not_le_of_gt hj)
    have hmul := congrArg (· * τ₀ ^ (N - 1 - (j₀ : ℕ))) hc
    rw [Finset.sum_mul, zero_mul] at hmul
    have h_term (j : Fin N) : (c j • τ₀ ^ (j : ℕ)) * τ₀ ^ (N - 1 - (j₀ : ℕ)) =
        if j = j₀ then c j₀ • τ₀ ^ (N - 1) else 0 := by
      rw [Algebra.smul_mul_assoc, ← pow_add]
      rcases lt_trichotomy j j₀ with hj | rfl | hj
      · simp [hj.ne, hj₀_min j hj]
      · simp [show (j₀ : ℕ) + (N - 1 - (j₀ : ℕ)) = N - 1 by omega]
      · have hge : N ≤ (j : ℕ) + (N - 1 - (j₀ : ℕ)) := by
          have : (j₀ : ℕ) < (j : ℕ) := hj
          have : (j₀ : ℕ) < N := j₀.isLt
          omega
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
        rw [hd, pow_add, hτ_pow, zero_mul, smul_zero]
        simp [hj.ne']
    simp_rw [powBasis_fn, h_term, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hmul
    have h0 : c j₀ • τ₀ ^ (N - 1) = 0 := hmul
    have h_res : τ₀ ^ (N - 1) = 0 := by
      have h1 := congrArg ((c j₀)⁻¹ • ·) h0
      rwa [smul_smul, inv_mul_cancel₀ hj₀_ne, one_smul, smul_zero] at h1
    exact hτ_prev h_res
  have h_span : Submodule.span k (Set.range powBasis_fn) = ⊤ := by
    rw [eq_top_iff]
    let S_sp := Submodule.span k (Set.range powBasis_fn)
    have h_down : ∀ d ≤ N, ∀ b : B, b ∈ m_B ^ (N - d) → b ∈ S_sp := by
      intro d hd
      induction d with
      | zero =>
        intro b hb
        rw [Nat.sub_zero, hm_B_principal, Ideal.span_singleton_pow, hτ_pow,
          Ideal.span_singleton_zero, Ideal.mem_bot] at hb
        rw [hb]; exact S_sp.zero_mem
      | succ d ih =>
        intro b hb
        have hr_lt : N - (d + 1) < N := by omega
        rw [hm_B_principal, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hb
        obtain ⟨a, rfl⟩ := hb
        have ha_split : a = (s a).fst • 1 + (a - (s a).fst • 1) := by abel
        rw [ha_split, mul_add, mul_smul_comm, mul_one]
        refine S_sp.add_mem ?_ (ih (by omega) _ ?_)
        · refine S_sp.smul_mem _ (Submodule.subset_span ⟨⟨N - (d + 1), hr_lt⟩, rfl⟩)
        · have hsub_mem : a - (s a).fst • 1 ∈ m_B := by
            rw [← hs_fst]; simp
          have hpow : (a - (s a).fst • 1) * τ₀ ^ (N - (d + 1)) ∈ m_B * m_B ^ (N - (d + 1)) :=
            Ideal.mul_mem_mul hsub_mem (by
              rw [hm_B_principal, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _)
          rw [mul_comm]
          rwa [← pow_succ', show N - (d + 1) + 1 = N - d by omega] at hpow
    intro b _
    have hb0 : b ∈ m_B ^ (N - N) := by simp
    exact h_down N le_rfl b hb0
  let bB : Module.Basis (Fin N) k B := Module.Basis.mk h_li h_span.ge
  have hfin_B : Module.finrank k B = N := (Module.finrank_eq_card_basis bB).trans (Fintype.card_fin N)
  refine ⟨B, inferInstance, inferInstance, hB_local, q_B, h_lift, s, τ₀, N, ?_,
    (hs_fst τ₀).mpr hτ₀_mem, hτ₀_snd, hτ_pow, fun b hb ↦ by
      have hmem : b ∈ m_B := (hs_fst b).mp hb
      rw [hm_B_principal, Ideal.mem_span_singleton] at hmem
      exact hmem, hs_comp⟩
  rwa [hfin_B] at h_finrank_S1

end Lib.HilbertGalois.Carayol
