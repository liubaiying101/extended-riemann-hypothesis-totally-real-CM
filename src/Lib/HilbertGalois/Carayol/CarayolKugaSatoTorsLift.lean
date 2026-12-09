module

public import Lib.HilbertGalois.Carayol.CarayolSelfDualBase
import Lib.HilbertGalois.Carayol.CarayolFiniteDenseAux1
import Lib.HilbertGalois.Carayol.CarayolKugaSatoAdelicTop
import Lib.HilbertGalois.Carayol.CarayolSelfDualLocalDuality
import Mathlib.Tactic.Lemma

/-!
# Adelic Torsion-Equivalence Lift to `B(𝔸_f)ˣ`

Proves `carayolAdelicLat_torsionEquiv_lift_mulRight`: lifts any `carayolOrder 𝒪 d`-linear
automorphism `T : (B(𝔸_f) ⧸ ℳ) ≃+ (B(𝔸_f) ⧸ ℳ)` to a unique adelic unit `k ∈ B(𝔸_f)ˣ`
stabilizing `ℳ` and acting by right multiplication `T ⟦u⟧ = ⟦u * k⟧`.
-/

@[expose] public section

noncomputable section

open NumberField Submodule
open scoped NumberField Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section AbstractLatLift

variable {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]

omit [IsTotallyReal F] [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] in
private lemma torsLift_existsUnique_on_lat
    (ℳ : AddSubgroup (carayolAdelicAlg D (cmCompositum F d)))
    (hℳ_comp : IsCompact (ℳ : Set (carayolAdelicAlg D (cmCompositum F d))))
    (hℳ_inter : ∀ z : carayolAdelicAlg D (cmCompositum F d),
      (∀ m : ℕ, 0 < m → ∃ y ∈ ℳ, z = m • y) → z = 0)
    (T₀ : (carayolAdelicAlg D (cmCompositum F d) ⧸ ℳ) ≃+
          (carayolAdelicAlg D (cmCompositum F d) ⧸ ℳ))
    (x : carayolAdelicAlg D (cmCompositum F d)) (hx : x ∈ ℳ) :
    ∃! y : carayolAdelicAlg D (cmCompositum F d), y ∈ ℳ ∧ ∀ m : ℕ, 0 < m →
      T₀ (QuotientAddGroup.mk' ℳ (carayolQInvSmul m x)) =
        QuotientAddGroup.mk' ℳ (carayolQInvSmul m y) := by
  let E := cmCompositum F d
  have _ : T2Space (carayolAdelicAlg D E) := carayolAdelicAlg_t2
  have _ : ContinuousAdd (carayolAdelicAlg D E) := quat_continuousAdd
  have _ : ContinuousSMul (New.𝔸f E) (carayolAdelicAlg D E) := carayolAdelicAlg_continuousSMul
  let mkQ : carayolAdelicAlg D E →+ (carayolAdelicAlg D E ⧸ ℳ) := QuotientAddGroup.mk' ℳ
  have hmkQ_zero (z : carayolAdelicAlg D E) : mkQ z = 0 ↔ z ∈ ℳ := QuotientAddGroup.eq_zero_iff z
  let C (m : PNat) : Set (carayolAdelicAlg D E) :=
    {y | T₀ (mkQ (carayolQInvSmul m.1 x)) = mkQ (carayolQInvSmul m.1 y)}
  have hC_closed (m : PNat) : IsClosed (C m) := by
    obtain ⟨u, hu⟩ := QuotientAddGroup.mk'_surjective ℳ (T₀ (mkQ (carayolQInvSmul m.1 x)))
    have hEq : C m = (fun y ↦ carayolQInvSmul m.1 y + (-u)) ⁻¹' (ℳ : Set _) := by
      ext y; simp only [C, Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, ← hu]
      rw [eq_comm, ← sub_eq_zero, ← mkQ.map_sub, hmkQ_zero, sub_eq_add_neg]
    rw [hEq]
    exact hℳ_comp.isClosed.preimage ((continuous_const_smul _).add continuous_const)
  have hfin (S : Finset PNat) : ((ℳ : Set _) ∩ ⋂ m ∈ S, C m).Nonempty := by
    let M : ℕ := ∏ m ∈ S, m.1
    have hM_pos : 0 < M := Finset.prod_pos fun m _ ↦ m.2
    obtain ⟨u, hu⟩ := QuotientAddGroup.mk'_surjective ℳ (T₀ (mkQ (carayolQInvSmul M x)))
    have hy_mem : M • u ∈ ℳ := (hmkQ_zero _).mp <| by
      calc mkQ (M • u) = M • mkQ u := map_nsmul mkQ M u
        _ = M • T₀ (mkQ (carayolQInvSmul M x)) := congrArg (M • ·) hu
        _ = T₀ (M • mkQ (carayolQInvSmul M x)) := (map_nsmul T₀ M _).symm
        _ = T₀ (mkQ (M • carayolQInvSmul M x)) := congrArg T₀ (map_nsmul mkQ M _).symm
        _ = T₀ (mkQ x) := by rw [nsmul_carayolQInvSmul hM_pos]
        _ = 0 := by rw [(hmkQ_zero x).mpr hx, T₀.map_zero]
    refine ⟨M • u, hy_mem, Set.mem_iInter₂.mpr fun m hm ↦ ?_⟩
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun m : PNat ↦ m.1) hm
    have hM_eq : M = m.1 * q := hq
    change T₀ (mkQ (carayolQInvSmul m.1 x)) = mkQ (carayolQInvSmul m.1 (M • u))
    have hqE : (q : E) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 ↦ hM_pos.ne' (by rw [hM_eq, h0, mul_zero])
    have h1 : carayolQInvSmul m.1 x = q • carayolQInvSmul M x := by
      dsimp only [carayolQInvSmul]
      rw [← Nat.cast_smul_eq_nsmul (New.𝔸f E) q, smul_smul,
        ← map_natCast (algebraMap E (New.𝔸f E)) q, ← map_mul]
      congr 2; rw [hM_eq]; push_cast; rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hqE, mul_one]
    have h2 : carayolQInvSmul m.1 (M • u) = q • u := by
      rw [hM_eq, mul_comm m.1 q, mul_smul, carayolQInvSmul_nsmul_comm, carayolQInvSmul_nsmul m.2]
    rw [h1, map_nsmul, map_nsmul, ← hu, ← map_nsmul, h2]
  obtain ⟨y, hyℳ, hyC⟩ := hℳ_comp.inter_iInter_nonempty C hC_closed hfin
  refine ⟨y, ⟨hyℳ, fun m hm ↦ Set.mem_iInter.mp hyC ⟨m, hm⟩⟩, fun y' ⟨_, hy'⟩ ↦ ?_⟩
  refine eq_of_sub_eq_zero (hℳ_inter _ fun m hm ↦ ?_)
  have hdiff : carayolQInvSmul m (y' - y) ∈ ℳ := by
    rw [carayolQInvSmul, smul_sub, ← hmkQ_zero, mkQ.map_sub]
    change mkQ (carayolQInvSmul m y') - mkQ (carayolQInvSmul m y) = 0
    rw [← hy' m hm, ← Set.mem_iInter.mp hyC ⟨m, hm⟩, sub_self]
  exact ⟨_, hdiff, (nsmul_carayolQInvSmul hm _).symm⟩

omit [IsCMField (cmCompositum F d)] in
private lemma torsLift_one (𝒪 : D.QuatOrder)
    (ℳ : AddSubgroup (carayolAdelicAlg D (cmCompositum F d)))
    (hℳ_open : IsOpen (ℳ : Set (carayolAdelicAlg D (cmCompositum F d))))
    (hℳ_comp : IsCompact (ℳ : Set (carayolAdelicAlg D (cmCompositum F d))))
    (hℳ_inter : ∀ z : carayolAdelicAlg D (cmCompositum F d),
      (∀ m : ℕ, 0 < m → ∃ y ∈ ℳ, z = m • y) → z = 0)
    (hℳ_ord : ∀ {r}, r ∈ carayolOrder 𝒪 d → ∀ {u}, u ∈ ℳ →
      carayolDiagEmbE D (cmCompositum F d) r * u ∈ ℳ)
    (T₀ : (carayolAdelicAlg D (cmCompositum F d) ⧸ ℳ) ≃+
          (carayolAdelicAlg D (cmCompositum F d) ⧸ ℳ))
    (hT₀ : ∀ r ∈ carayolOrder 𝒪 d, ∀ u v : carayolAdelicAlg D (cmCompositum F d),
      T₀ (QuotientAddGroup.mk' ℳ u) = QuotientAddGroup.mk' ℳ v →
      T₀ (QuotientAddGroup.mk' ℳ (carayolDiagEmbE D (cmCompositum F d) r * u)) =
        QuotientAddGroup.mk' ℳ (carayolDiagEmbE D (cmCompositum F d) r * v)) :
    ∃ k : carayolAdelicAlg D (cmCompositum F d),
      (∀ x ∈ ℳ, x * k ∈ ℳ) ∧ ∀ u, T₀ (QuotientAddGroup.mk' ℳ u) = QuotientAddGroup.mk' ℳ (u * k) := by
  let E := cmCompositum F d
  have _ : T2Space (carayolAdelicAlg D E) := carayolAdelicAlg_t2
  have _ : ContinuousAdd (carayolAdelicAlg D E) := quat_continuousAdd
  have _ : ContinuousSMul (New.𝔸f E) (carayolAdelicAlg D E) := carayolAdelicAlg_continuousSMul
  let mkQ : carayolAdelicAlg D E →+ (carayolAdelicAlg D E ⧸ ℳ) := QuotientAddGroup.mk' ℳ
  choose L hL using fun x (hx : x ∈ ℳ) ↦ torsLift_existsUnique_on_lat ℳ hℳ_comp hℳ_inter T₀ x hx
  have hL_mem (x : carayolAdelicAlg D E) (hx : x ∈ ℳ) : L x hx ∈ ℳ := (hL x hx).1.1
  have hL_eq (x : carayolAdelicAlg D E) (hx : x ∈ ℳ) (m : ℕ) (hm : 0 < m) :
      T₀ (mkQ (carayolQInvSmul m x)) = mkQ (carayolQInvSmul m (L x hx)) := (hL x hx).1.2 m hm
  have hL_uniq (x : carayolAdelicAlg D E) (hx : x ∈ ℳ) (y' : carayolAdelicAlg D E)
      (hy' : y' ∈ ℳ ∧ ∀ m : ℕ, 0 < m → T₀ (mkQ (carayolQInvSmul m x)) = mkQ (carayolQInvSmul m y')) :
      y' = L x hx := (hL x hx).2 y' hy'
  have hL_add {x₁ x₂} (h₁ : x₁ ∈ ℳ) (h₂ : x₂ ∈ ℳ) : L (x₁ + x₂) (ℳ.add_mem h₁ h₂) = L x₁ h₁ + L x₂ h₂ :=
    (hL_uniq _ _ _ ⟨ℳ.add_mem (hL_mem x₁ h₁) (hL_mem x₂ h₂), fun m hm ↦ by
      rw [carayolQInvSmul, smul_add, mkQ.map_add, T₀.map_add, carayolQInvSmul, smul_add, mkQ.map_add]
      exact congrArg₂ (· + ·) (hL_eq x₁ h₁ m hm) (hL_eq x₂ h₂ m hm)⟩).symm
  have hL_nsmul {x} (hx : x ∈ ℳ) (n : ℕ) : L (n • x) (ℳ.nsmul_mem hx n) = n • L x hx := by
    induction n with
    | zero =>
      simp only [zero_smul]
      exact (hL_uniq 0 ℳ.zero_mem 0 ⟨ℳ.zero_mem, fun m _ ↦ by simp [carayolQInvSmul]⟩).symm
    | succ n ih =>
      have h1 : L ((n + 1) • x) (ℳ.nsmul_mem hx (n + 1)) =
          L (n • x + x) (ℳ.add_mem (ℳ.nsmul_mem hx n) hx) := by
        congr 1; exact succ_nsmul x n
      rw [h1, hL_add (ℳ.nsmul_mem hx n) hx, ih, succ_nsmul]
  have hclear (u : carayolAdelicAlg D E) : ∃ m : ℕ, 0 < m ∧ m • u ∈ ℳ := by
    obtain ⟨m, hm, hmu⟩ := New.exists_natCast_smul_mem_of_isCompact E isCompact_singleton
      (hℳ_open.mem_nhds ℳ.zero_mem) (K := {u})
    exact ⟨m, Nat.pos_of_ne_zero hm, by
      have := hmu u rfl; rwa [Nat.cast_smul_eq_nsmul (New.𝔸f E) m u] at this⟩
  let Lext (u : carayolAdelicAlg D E) : carayolAdelicAlg D E :=
    carayolQInvSmul (hclear u).choose (L ((hclear u).choose • u) (hclear u).choose_spec.2)
  have hLext_eq (u : carayolAdelicAlg D E) {m : ℕ} (hm : 0 < m) (hmu : m • u ∈ ℳ) :
      Lext u = carayolQInvSmul m (L (m • u) hmu) := by
    let m₀ := (hclear u).choose; have hm₀ : 0 < m₀ := (hclear u).choose_spec.1
    have hmu₀ : m₀ • u ∈ ℳ := (hclear u).choose_spec.2
    have h1 : m • L (m₀ • u) hmu₀ = m₀ • L (m • u) hmu := by
      rw [← hL_nsmul hmu₀ m, ← hL_nsmul hmu m₀]; congr 1; rw [← mul_smul, mul_comm, mul_smul]
    have h2 := congrArg (fun v ↦ carayolQInvSmul m (carayolQInvSmul m₀ v)) h1
    rw [carayolQInvSmul_nsmul_comm m₀ m, carayolQInvSmul_nsmul hm, carayolQInvSmul_nsmul hm₀] at h2
    exact h2
  have hLext_ℳ {x} (hx : x ∈ ℳ) : Lext x = L x hx := by
    have h1 := hLext_eq x one_pos (by simpa using hx)
    simpa [carayolQInvSmul] using h1
  have hLext_add (u v : carayolAdelicAlg D E) : Lext (u + v) = Lext u + Lext v := by
    obtain ⟨m₁, hm₁, h₁⟩ := hclear u; obtain ⟨m₂, hm₂, h₂⟩ := hclear v
    have hm : 0 < m₁ * m₂ := Nat.mul_pos hm₁ hm₂
    have hu' : (m₁ * m₂) • u ∈ ℳ := by rw [mul_comm, mul_smul]; exact ℳ.nsmul_mem h₁ m₂
    have hv' : (m₁ * m₂) • v ∈ ℳ := by rw [mul_smul]; exact ℳ.nsmul_mem h₂ m₁
    have huv : (m₁ * m₂) • (u + v) ∈ ℳ := by rw [smul_add]; exact ℳ.add_mem hu' hv'
    have hLuv : L ((m₁ * m₂) • (u + v)) huv =
        L ((m₁ * m₂) • u + (m₁ * m₂) • v) (ℳ.add_mem hu' hv') := by
      congr 1; exact smul_add _ _ _
    rw [hLext_eq (u + v) hm huv, hLext_eq u hm hu', hLext_eq v hm hv', hLuv, hL_add hu' hv',
      carayolQInvSmul, carayolQInvSmul, carayolQInvSmul, smul_add]
  have hLext_T (u : carayolAdelicAlg D E) : T₀ (mkQ u) = mkQ (Lext u) := by
    obtain ⟨m, hm, hmu⟩ := hclear u
    rw [hLext_eq u hm hmu, ← hL_eq (m • u) hmu m hm, carayolQInvSmul_nsmul hm]
  have hLext_ord {r} (hr : r ∈ carayolOrder 𝒪 d) (u : carayolAdelicAlg D E) :
      Lext (carayolDiagEmbE D E r * u) = carayolDiagEmbE D E r * Lext u := by
    obtain ⟨m, hm, hmu⟩ := hclear u
    have hru_eq : m • (carayolDiagEmbE D E r * u) = carayolDiagEmbE D E r * (m • u) := by
      rw [nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, Nat.cast_comm, mul_assoc]
    have hru : m • (carayolDiagEmbE D E r * u) ∈ ℳ := hru_eq ▸ hℳ_ord hr hmu
    have hL_r : L (carayolDiagEmbE D E r * (m • u)) (hℳ_ord hr hmu) =
        carayolDiagEmbE D E r * L (m • u) hmu :=
      (hL_uniq (carayolDiagEmbE D E r * (m • u)) (hℳ_ord hr hmu) _
        ⟨hℳ_ord hr (hL_mem _ hmu), fun n hn ↦ by
          rw [carayolQInvSmul, carayolQInvSmul, ← Algebra.mul_smul_comm, ← Algebra.mul_smul_comm]
          exact hT₀ r hr _ _ (hL_eq _ hmu n hn)⟩).symm
    have hL_eq_r : L (m • (carayolDiagEmbE D E r * u)) hru =
        L (carayolDiagEmbE D E r * (m • u)) (hℳ_ord hr hmu) := by congr 1
    rw [hLext_eq _ hm hru, hLext_eq u hm hmu, hL_eq_r, hL_r,
      carayolQInvSmul, carayolQInvSmul, Algebra.mul_smul_comm]
  let fL : carayolAdelicAlg D E →+ carayolAdelicAlg D E :=
    { toFun := Lext, map_zero' := by have := hLext_add 0 0; simpa using this.symm, map_add' := hLext_add }
  have hLext_rat (r : carayolAlg D E) : Lext (carayolDiagEmbE D E r) = carayolDiagEmbE D E r * Lext 1 := by
    have hr : r ∈ Submodule.span ℚ (carayolOrder 𝒪 d : Set _) :=
      (carayolOrder_span_rat 𝒪 d).symm ▸ Submodule.mem_top
    refine Submodule.span_induction (fun y hy ↦ by simpa using hLext_ord hy 1)
      (by rw [map_zero, zero_mul]; exact fL.map_zero)
      (fun x y _ _ hx hy ↦ by rw [map_add, add_mul, hLext_add, hx, hy]) (fun q x _ hx ↦ ?_) hr
    have hsm (c : ℚ) (v : carayolAdelicAlg D E) :
        Lext (algebraMap E (New.𝔸f E) (c : E) • v) = algebraMap E (New.𝔸f E) (c : E) • Lext v := by
      have hden : c.den • fL (algebraMap E (New.𝔸f E) (c : E) • v) =
          c.den • (algebraMap E (New.𝔸f E) (c : E) • fL v) := by
        have hc_eq : (c.den : New.𝔸f E) * algebraMap E (New.𝔸f E) (c : E) = (c.num : New.𝔸f E) := by
          rw [← map_natCast (algebraMap E (New.𝔸f E)) c.den, ← map_mul,
            show (c.den : E) * (c : E) = (c.num : E) from by
              rw [← Rat.cast_natCast, ← Rat.cast_mul, mul_comm, Rat.mul_den_eq_num, Rat.cast_intCast], map_intCast]
        rw [← map_nsmul fL, ← Nat.cast_smul_eq_nsmul (New.𝔸f E) c.den, smul_smul, hc_eq,
          Int.cast_smul_eq_zsmul (New.𝔸f E), map_zsmul fL, ← Int.cast_smul_eq_zsmul (New.𝔸f E), ← hc_eq,
          ← smul_smul, Nat.cast_smul_eq_nsmul]
      have := congrArg (carayolQInvSmul c.den) hden
      rwa [carayolQInvSmul_nsmul c.pos, carayolQInvSmul_nsmul c.pos] at this
    have hq_emb : carayolDiagEmbE D E (q • x) = algebraMap E (New.𝔸f E) (q : E) • carayolDiagEmbE D E x := by
      have h1 : q • x = algebraMap E (carayolAlg D E) (q : E) * x := by
        rw [← Algebra.smul_def, ← IsScalarTower.algebraMap_smul E q x, eq_ratCast]
      have h2 : carayolDiagEmbE D E (algebraMap E (carayolAlg D E) (q : E)) =
          algebraMap (New.𝔸f E) (carayolAdelicAlg D E) (algebraMap E (New.𝔸f E) (q : E)) :=
        QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _)
      rw [h1, map_mul, h2, ← Algebra.smul_def]
    rw [hq_emb, hsm, hx, smul_mul_assoc]
  have hLext_cont : Continuous Lext := by
    have hcont0 : ContinuousAt fL 0 := by
      rw [ContinuousAt, fL.map_zero, Filter.tendsto_def]
      intro U hU
      obtain ⟨N, hN, hN_mem⟩ := New.exists_natCast_smul_mem_of_isCompact E hℳ_comp hU
      have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
      have hNℳ_open : IsOpen ((fun z : carayolAdelicAlg D E ↦ carayolQInvSmul N z) ⁻¹' (ℳ : Set _)) :=
        hℳ_open.preimage (continuous_const_smul _)
      refine Filter.mem_of_superset (hNℳ_open.mem_nhds (by simp [carayolQInvSmul, ℳ.zero_mem])) fun z hz ↦ ?_
      have hfz : fL z = (N : New.𝔸f E) • L (carayolQInvSmul N z) hz := by
        have h1 : Lext (N • carayolQInvSmul N z) = N • L (carayolQInvSmul N z) hz := by
          rw [hLext_ℳ (ℳ.nsmul_mem hz N), hL_nsmul hz N]
        change Lext z = _
        rw [Nat.cast_smul_eq_nsmul (New.𝔸f E) N, ← h1, nsmul_carayolQInvSmul hN_pos z]
      rw [Set.mem_preimage, hfz]; exact hN_mem _ (hL_mem _ hz)
    refine continuous_iff_continuousAt.mpr fun u₀ ↦ ?_
    have heq : (fL : carayolAdelicAlg D E → carayolAdelicAlg D E) =
        (fun w ↦ fL u₀ + w) ∘ fL ∘ (fun z ↦ z + (-u₀)) := by
      funext z; change fL z = fL u₀ + fL (z + (-u₀))
      rw [← fL.map_add, add_comm u₀, add_assoc, neg_add_cancel, add_zero]
    change ContinuousAt fL u₀; rw [heq]
    have hcomp1 : ContinuousAt (fL ∘ fun z ↦ z + (-u₀)) u₀ :=
      ContinuousAt.comp (show ContinuousAt fL ((fun z ↦ z + (-u₀)) u₀) by
        dsimp only; rw [add_neg_cancel]; exact hcont0)
        (continuous_id.add continuous_const).continuousAt
    exact (continuous_const.add continuous_id).continuousAt.comp hcomp1
  have hLext_eq_mul (u : carayolAdelicAlg D E) : Lext u = u * Lext 1 :=
    congrFun ((denseRange_carayolDiagEmbE_mul' (F := F) (D := D) (E := E) 1).equalizer hLext_cont
      (carayolAdelicAlg_continuous_mul_right _) (funext fun r ↦ by simpa using hLext_rat r)) u
  refine ⟨Lext 1, fun x hx ↦ ?_, fun u ↦ by rw [hLext_T, hLext_eq_mul]⟩
  rw [← hLext_eq_mul, hLext_ℳ hx]; exact hL_mem x hx

end AbstractLatLift

section TorsionLift

variable {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]

/-- Lift an `𝒪_B`-linear automorphism `T : (B(𝔸_f) ⧸ ℳ) ≃+ (B(𝔸_f) ⧸ ℳ)` to right multiplication
by a unique `k ∈ B(𝔸_f)ˣ` stabilizing `ℳ`. -/
theorem carayolAdelicLat_torsionEquiv_lift_mulRight (𝒪 : D.QuatOrder)
    {α : (carayolAlg D (cmCompositum F d))ˣ} (hα_herm : carayolStar α.val = α.val)
    {Q : Finset ℕ} {b : ℕ → ℤ}
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    (T : (carayolAdelicAlg D (cmCompositum F d) ⧸ carayolSelfDualAdelicLat 𝒪 d α Q b) ≃+
         (carayolAdelicAlg D (cmCompositum F d) ⧸ carayolSelfDualAdelicLat 𝒪 d α Q b))
    (hT_ord : ∀ r ∈ carayolOrder 𝒪 d, ∀ u v : carayolAdelicAlg D (cmCompositum F d),
      T (QuotientAddGroup.mk u) = QuotientAddGroup.mk v →
      T (QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d) r * u)) =
        QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d) r * v)) :
    ∃! k : carayolAdelicUnits D (cmCompositum F d),
      (∀ u, u ∈ carayolSelfDualAdelicLat 𝒪 d α Q b ↔ u * k.val ∈ carayolSelfDualAdelicLat 𝒪 d α Q b) ∧
      ∀ u, T (QuotientAddGroup.mk u) = QuotientAddGroup.mk (u * k.val) := by
  let E := cmCompositum F d; let ℳ := carayolSelfDualAdelicLat 𝒪 d α Q b
  have hℳ_open := (isOpen_and_commensurable_carayolSelfDual 𝒪 d α Q b 1).1
  have hℳ_comp := isCompact_carayolSelfDualAdelicLat 𝒪 α Q b
  have hℳ_inter : ∀ z : carayolAdelicAlg D E, (∀ m : ℕ, 0 < m → ∃ y ∈ ℳ, z = m • y) → z = 0 :=
    fun _ hz ↦ carayolSelfDualAdelicLat_inter_nsmul_eq_zero 𝒪 α Q b hz
  have hℳ_ord : ∀ {r}, r ∈ carayolOrder 𝒪 d → ∀ {u}, u ∈ ℳ → carayolDiagEmbE D E r * u ∈ ℳ :=
    fun {_} hr {_} hu ↦ carayolSelfDualAdelicLat_left_mul_order 𝒪 hα_herm hα_unit hr hu
  let mkQ : carayolAdelicAlg D E →+ (carayolAdelicAlg D E ⧸ ℳ) := QuotientAddGroup.mk' ℳ
  have hmkQ_zero (z : carayolAdelicAlg D E) : mkQ z = 0 ↔ z ∈ ℳ := QuotientAddGroup.eq_zero_iff z
  obtain ⟨k, hk_ℳ, hk_T⟩ := torsLift_one 𝒪 ℳ hℳ_open hℳ_comp hℳ_inter hℳ_ord T hT_ord
  have hTinv_ord : ∀ r ∈ carayolOrder 𝒪 d, ∀ u v, T.symm (mkQ u) = mkQ v →
      T.symm (mkQ (carayolDiagEmbE D E r * u)) = mkQ (carayolDiagEmbE D E r * v) := fun r hr u v h ↦ by
    apply T.injective; rw [T.apply_symm_apply]
    exact (hT_ord r hr v u (by change T (mkQ v) = mkQ u; rw [← h, T.apply_symm_apply])).symm
  obtain ⟨k', hk'_ℳ, hk'_T⟩ := torsLift_one 𝒪 ℳ hℳ_open hℳ_comp hℳ_inter hℳ_ord T.symm hTinv_ord
  have hkk' : k * k' = 1 := sub_eq_zero.mp <| carayol_eq_zero_of_forall_mem_ℳ_mul_eq_zero 𝒪 α Q b fun x _ ↦
    hℳ_inter _ fun m hm ↦ ⟨carayolQInvSmul m (x * (k * k' - 1)), by
      rw [← hmkQ_zero, mul_sub, mul_one, carayolQInvSmul, smul_sub, mkQ.map_sub, sub_eq_zero,
        ← mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc]
      change mkQ (carayolQInvSmul m x * k * k') = mkQ (carayolQInvSmul m x)
      rw [← hk'_T, ← hk_T, T.symm_apply_apply], (nsmul_carayolQInvSmul hm _).symm⟩
  have hk'k : k' * k = 1 := sub_eq_zero.mp <| carayol_eq_zero_of_forall_mem_ℳ_mul_eq_zero 𝒪 α Q b fun x _ ↦
    hℳ_inter _ fun m hm ↦ ⟨carayolQInvSmul m (x * (k' * k - 1)), by
      rw [← hmkQ_zero, mul_sub, mul_one, carayolQInvSmul, smul_sub, mkQ.map_sub, sub_eq_zero,
        ← mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc]
      change mkQ (carayolQInvSmul m x * k' * k) = mkQ (carayolQInvSmul m x)
      rw [← hk_T, ← hk'_T, T.apply_symm_apply], (nsmul_carayolQInvSmul hm _).symm⟩
  let ku : carayolAdelicUnits D E := ⟨k, k', hkk', hk'k⟩
  refine ⟨ku, ⟨fun u ↦ ⟨hk_ℳ u, fun hu ↦ by
    have := hk'_ℳ (u * k) hu; rwa [mul_assoc, hkk', mul_one] at this⟩, hk_T⟩, fun ku' ⟨_, hku'⟩ ↦ ?_⟩
  exact Units.ext <| sub_eq_zero.mp <| carayol_eq_zero_of_forall_mem_ℳ_mul_eq_zero 𝒪 α Q b fun x _ ↦
    hℳ_inter _ fun m hm ↦ ⟨carayolQInvSmul m (x * (ku'.val - k)), by
      rw [← hmkQ_zero, mul_sub, carayolQInvSmul, smul_sub, mkQ.map_sub, sub_eq_zero, ← smul_mul_assoc, ← smul_mul_assoc]
      exact (hku' (carayolQInvSmul m x)).symm.trans (hk_T (carayolQInvSmul m x)), (nsmul_carayolQInvSmul hm _).symm⟩

end TorsionLift

end Lib.HilbertGalois.Carayol
