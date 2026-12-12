module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
import Lib.ClassField.Local.ArtinMap
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Connected.Separation
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Shared helpers for `p = 2` totally real quadratic steps

Provides `isOpen_sq_mul_set`, `exists_local_sq_class_eq_ker`, `quadFixingSubgroup`,
`quadFixingEquiv`, `localArtin_localNormAt`, `exists_localNormAt_eq`, and `v_localNormAt_pow`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField nonZeroDivisors Pointwise

namespace Lib.HilbertGalois.BaseChange

section TotallyRealQuadHelpers

lemma isOpen_sq_mul_set {F : Type} [Field F] [NumberField F]
    (u : New.FinPlace F) (d : (New.LocField u)ˣ) :
    IsOpen {z : New.LocField u | ∃ c : (New.LocField u)ˣ, z = d.val * c.val ^ 2} := by
  have h_eq : {z : New.LocField u | ∃ c : (New.LocField u)ˣ, z = d.val * c.val ^ 2} =
      (fun w : New.LocField u ↦ d.val * w) ''
        (Units.val '' ((powMonoidHom 2 : (New.LocField u)ˣ →* (New.LocField u)ˣ).range :
          Set (New.LocField u)ˣ)) := by
    ext z
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c.val ^ 2, ⟨c ^ 2, ⟨c, rfl⟩, Units.val_pow_eq_pow_val c 2⟩, hc.symm⟩,
      fun ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, h⟩ ↦ ⟨c, h ▸ by simp [Units.val_pow_eq_pow_val]⟩⟩
  rw [h_eq]
  exact (Homeomorph.mulLeft₀ d.val d.ne_zero).isOpenMap _
    (Units.isOpenMap_val _ (New.isOpen_of_forall_pow_mem two_ne_zero fun y ↦ ⟨y, rfl⟩))

private lemma finite_quot_pow2 {F : Type} [Field F] [NumberField F]
    (v : New.FinPlace F) (x : (New.LocField v)ˣ) (hx : Valued.v x.val = WithZero.exp (-1)) :
    Finite ((New.LocField v)ˣ ⧸ (powMonoidHom 2 : (New.LocField v)ˣ →* (New.LocField v)ˣ).range) := by
  classical
  let S₂ : Subgroup (New.LocField v)ˣ := (powMonoidHom 2).range
  let ι : (New.LocInt v)ˣ →* (New.LocField v)ˣ := Units.map (New.LocInt v).subtype.toMonoidHom
  let _ : CompactSpace (New.LocInt v) := New.compactSpace_LocInt v
  have h_cont_ι : Continuous ι := Units.continuous_iff.mpr
    ⟨continuous_subtypeVal.comp Units.continuous_val,
      continuous_subtypeVal.comp (Units.continuous_val.comp continuous_inv)⟩
  have : Finite ((New.LocInt v)ˣ ⧸ S₂.comap ι) :=
    Subgroup.quotient_finite_of_isOpen _
      ((New.isOpen_of_forall_pow_mem (T := S₂) two_ne_zero fun y ↦ ⟨y, rfl⟩).preimage h_cont_ι)
  refine Finite.of_surjective (fun p : ((New.LocInt v)ˣ ⧸ S₂.comap ι) × Fin 2 ↦
      (QuotientGroup.mk (ι p.1.out * x ^ p.2.val) : (New.LocField v)ˣ ⧸ S₂)) fun qy ↦ ?_
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective qy
  let k : ℤ := -(Valued.v y.val).log
  have hval_yx : Valued.v (y * x ^ (-k)).val = 1 := by
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, Valuation.map_mul, map_zpow₀, hx,
      ← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one, neg_neg,
      ← WithZero.exp_log (Valued.v.ne_zero_iff.mpr y.ne_zero), ← WithZero.exp_add,
      show (Valued.v y.val).log + k = 0 by dsimp [k]; ring, WithZero.exp_zero]
  let u : (New.LocInt v)ˣ := ⟨⟨(y * x ^ (-k)).val, New.mem_LocInt.mpr hval_yx.le⟩,
    ⟨((y * x ^ (-k))⁻¹).val, New.mem_LocInt.mpr (by rw [Units.val_inv_eq_inv_val, map_inv₀, hval_yx, inv_one])⟩,
    Subtype.ext (congrArg Units.val (mul_inv_cancel (y * x ^ (-k)))),
    Subtype.ext (congrArg Units.val (inv_mul_cancel (y * x ^ (-k))))⟩
  have hy_eq : y = ι u * x ^ k := Units.ext (by
    change y.val = (y * x ^ (-k)).val * (x ^ k).val
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, mul_assoc,
      ← zpow_add₀ (Units.ne_zero x), neg_add_cancel, zpow_zero, mul_one])
  let i : Fin 2 := if k % 2 = 0 then 0 else 1
  have hk_split : k = 2 * (k / 2) + (i.val : ℤ) := by
    have : (i.val : ℤ) = k % 2 := by rcases Int.emod_two_eq_zero_or_one k with hk | hk <;> simp [i, hk]
    rw [this, Int.mul_ediv_add_emod]
  let qu : (New.LocInt v)ˣ ⧸ S₂.comap ι := QuotientGroup.mk u
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (S₂.comap ι) u
  have hx_sq : x ^ (2 * (k / 2)) ∈ S₂ :=
    ⟨x ^ (k / 2), by simp only [powMonoidHom_apply]; rw [← zpow_natCast, ← zpow_mul]; ring_nf⟩
  refine ⟨⟨qu, i⟩, (QuotientGroup.eq.mpr ?_).symm⟩
  dsimp
  rw [hy_eq, show qu.out = u * s from hs, map_mul, hk_split, zpow_add, zpow_natCast]
  rw [show (ι u * (x ^ (2 * (k / 2)) * x ^ i.val))⁻¹ * (ι u * ι s * x ^ i.val) =
      (x ^ (2 * (k / 2)))⁻¹ * ι s by
    rw [mul_assoc (ι u), mul_comm (ι s) (x ^ i.val), ← mul_assoc]; group]
  exact S₂.mul_mem (S₂.inv_mem hx_sq) s.2

lemma exists_local_sq_class_eq_ker {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    (v : New.FinPlace F) (x : (New.LocField v)ˣ) (hx : Valued.v x.val = WithZero.exp (-1))
    (H : Subgroup (New.LocField v)ˣ) (hH_idx : H.index = 2) (hH_ne_top : H ≠ ⊤) :
    let A := New.placeOver (K := F) v
    ∃ (p : ℕ) (_hp : Fact p.Prime) (_alg : Algebra (New.LocField v) (PadicAlgCl p)) (j : New.Ω →+* PadicAlgCl p)
      (emb : New.IsCompletionEmb v p Gal(New.Ω/F) A j), letI := emb
      ∃ (d_v : (New.LocField v)ˣ) (r_v : PadicAlgCl p) (χ_v : New.QZChar (New.decompGroup Gal(New.Ω/F) A)),
        r_v ^ 2 = algebraMap (New.LocField v) (PadicAlgCl p) d_v.val ∧
        (∀ y : (New.LocField v)ˣ, New.QZChar.abelianLift χ_v (New.localArtin Gal(New.Ω/F) A v y) = 1 ↔ y ∈ H) ∧
        (∀ g : New.decompGroup Gal(New.Ω/F) A, g ∈ New.QZChar.ker χ_v ↔ g • r_v = r_v) ∧
        (New.QZChar.ker χ_v).index = 2 ∧ ¬ IsSquare d_v.val := by
  classical
  intro A; have hA : New.IsPlaceOver A v := v.isPlaceOver_placeOver
  obtain ⟨p, hp, alg, j, ⟨emb⟩⟩ := hA.exists_isCompletionEmb Gal(New.Ω/F); let := hp; let := alg; let := emb
  let D := New.decompGroup Gal(New.Ω/F) A; let k := New.LocField v; let S₂ : Subgroup kˣ := (powMonoidHom 2).range
  have : Finite (kˣ ⧸ S₂) := finite_quot_pow2 v x hx
  have hS₂_le : S₂ ≤ H := by rintro _ ⟨y, rfl⟩; simpa [← hH_idx] using H.pow_index_mem y
  choose r hr using fun d : kˣ ↦ IsAlgClosed.exists_pow_nat_eq (algebraMap k (PadicAlgCl p) d.val) (by norm_num : 0 < 2)
  have hr_ne (d : kˣ) : r d ≠ 0 := fun h0 ↦ (map_ne_zero (algebraMap k (PadicAlgCl p))).mpr d.ne_zero (by simpa [h0] using (hr d).symm)
  let ξ (d : kˣ) (g : D) : ZMod 2 := if g • r d = r d then 0 else 1
  let sgn (a : ZMod 2) : PadicAlgCl p := if a = 0 then 1 else -1
  have hz2 (a : ZMod 2) : a = 0 ∨ a = 1 :=
    (Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp a.val_lt)).imp (fun h ↦ ZMod.val_injective 2 h) fun h ↦ ZMod.val_injective 2 (by simpa [ZMod.val_one] using h)
  have h1m1 : (1 : PadicAlgCl p) ≠ -1 := fun h ↦ two_ne_zero (by linear_combination h : (2 : PadicAlgCl p) = 0)
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  have hsgn_inj (a b : ZMod 2) : sgn a = sgn b ↔ a = b := by
    rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl <;> simp [sgn, h1m1, h1m1.symm, one_ne_zero, zero_ne_one]
  have hsgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
    rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl <;> simp [sgn, one_ne_zero, h11]
  have hξ_pow (d : kˣ) (g : D) : g • r d = sgn (ξ d g) * r d := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← smul_pow', hr d, smul_algebraMap] : (g • r d) ^ 2 = (r d) ^ 2) with h | h
    · simp [ξ, sgn, h]
    · have hne : -r d ≠ r d := fun heq ↦ hr_ne d ((mul_eq_zero.mp (by linear_combination -heq : (2 : PadicAlgCl p) * r d = 0)).resolve_left two_ne_zero)
      simp [ξ, sgn, h, hne]
  have hξ_mul_g (d : kˣ) (g₁ g₂ : D) : ξ d (g₁ * g₂) = ξ d g₁ + ξ d g₂ := (hsgn_inj _ _).mp (mul_right_cancel₀ (hr_ne d) <| by
    have hfix (a : ZMod 2) : g₁ • sgn a = sgn a := by rcases hz2 a with rfl | rfl <;> simp [sgn]
    calc sgn (ξ d (g₁ * g₂)) * r d = g₁ • (sgn (ξ d g₂) * r d) := by rw [← hξ_pow d (g₁ * g₂), mul_smul, hξ_pow d g₂]
      _ = sgn (ξ d g₁ + ξ d g₂) * r d := by rw [smul_mul', hfix, hξ_pow d g₁, hsgn_add]; ring)
  have hξ_mul_d (d₁ d₂ : kˣ) (g : D) : ξ (d₁ * d₂) g = ξ d₁ g + ξ d₂ g := (hsgn_inj _ _).mp <| by
    let u : PadicAlgCl p := r (d₁ * d₂) / (r d₁ * r d₂)
    have hu_sq : u ^ 2 = 1 := by dsimp [u]; rw [div_pow, mul_pow, hr, hr, hr, Units.val_mul, map_mul, div_self (mul_ne_zero ((map_ne_zero _).mpr d₁.ne_zero) ((map_ne_zero _).mpr d₂.ne_zero))]
    have hu_fix : g • u = u := by rcases sq_eq_one_iff.mp hu_sq with h | h <;> simp [h]
    exact mul_right_cancel₀ (mul_ne_zero (div_ne_zero (hr_ne _) (mul_ne_zero (hr_ne _) (hr_ne _))) (mul_ne_zero (hr_ne d₁) (hr_ne d₂))) (by
      calc sgn (ξ (d₁ * d₂) g) * (u * (r d₁ * r d₂)) = g • (u * (r d₁ * r d₂)) := by rw [show u * (r d₁ * r d₂) = r (d₁ * d₂) from div_mul_cancel₀ _ (mul_ne_zero (hr_ne d₁) (hr_ne d₂)), ← hξ_pow]
        _ = u * ((g • r d₁) * (g • r d₂)) := by rw [smul_mul', smul_mul', hu_fix]
        _ = sgn (ξ d₁ g + ξ d₂ g) * (u * (r d₁ * r d₂)) := by rw [hξ_pow d₁ g, hξ_pow d₂ g, hsgn_add]; ring)
  have hξ_cont (d : kˣ) : Continuous (ξ d) := by
    let ψ : D →* Multiplicative (ZMod 2) := ⟨⟨fun g ↦ Multiplicative.ofAdd (ξ d g), by simp [ξ]⟩, fun g₁ g₂ ↦ by simp [hξ_mul_g]⟩
    exact continuous_ofAdd.comp (ψ.continuous_of_isOpen_ker (show IsOpen (ψ.ker : Set D) from
      (show (ψ.ker : Set D) = {g : D | g • r d = r d} from Set.ext fun g ↦ by simp [ψ, ξ, MonoidHom.mem_ker]) ▸ emb.toIsLocalGalois.isOpen_stabilizer (r d)))
  let χ (d : kˣ) : New.QZChar D := New.QZChar.ofZModCocycle 2 ⟨ξ d, hξ_cont d, fun g₁ g₂ ↦ by simp [hξ_mul_g]⟩
  have hχ_mul (d₁ d₂ : kˣ) : χ (d₁ * d₂) = χ d₁ + χ d₂ := by ext g; change New.QZ.ofZMod 2 (ξ (d₁ * d₂) g) = New.QZ.ofZMod 2 (ξ d₁ g) + New.QZ.ofZMod 2 (ξ d₂ g); rw [hξ_mul_d, map_add]
  have hχ_two (d : kˣ) : (2 : ℕ) • χ d = 0 := by ext g; change 2 • New.QZ.ofZMod 2 (ξ d g) = 0; rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
  have hχ_sq (c : kˣ) : χ (c ^ 2) = 0 := by simpa [sq, hχ_mul, two_smul] using hχ_two c
  let G := Additive (kˣ ⧸ S₂); have : Finite G := inferInstanceAs (Finite (kˣ ⧸ S₂))
  let toG (y : kˣ) : G := Additive.ofMul (QuotientGroup.mk y)
  have mkG (q : G) : ∃ y : kˣ, q = toG y := by obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective q.toMul; exact ⟨y, congrArg Additive.ofMul hy.symm⟩
  let Φ₁ (d : kˣ) : G →+ New.QZ := (QuotientGroup.lift S₂ ((New.QZChar.abelianLift (χ d)).comp (New.localArtin Gal(New.Ω/F) A v)) fun y ⟨c, hc⟩ ↦ by
    subst hc; simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, powMonoidHom_apply, map_pow]
    exact Quotient.inductionOn (New.localArtin Gal(New.Ω/F) A v c) fun g ↦ by simp only [← _root_.toAdd_eq_zero, toAdd_pow]; exact congrArg (fun φ : New.QZChar D ↦ φ.val g) (hχ_two d)).toAdditive
  have hΦ₁_mul (d₁ d₂ : kˣ) : Φ₁ (d₁ * d₂) = Φ₁ d₁ + Φ₁ d₂ := AddMonoidHom.ext fun q ↦ by
    obtain ⟨y, rfl⟩ := mkG q; obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (New.localArtin Gal(New.Ω/F) A v y)
    change (New.QZChar.abelianLift (χ (d₁ * d₂)) _).toAdd = (New.QZChar.abelianLift (χ d₁) _).toAdd + (New.QZChar.abelianLift (χ d₂) _).toAdd
    rw [← hg]; simp only [New.QZChar.abelianLift_mk, toAdd_ofAdd, hχ_mul]; rfl
  let Φ_hom : kˣ →* Multiplicative (G →+ New.QZ) := ⟨⟨fun d ↦ Multiplicative.ofAdd (Φ₁ d), Multiplicative.toAdd.injective (AddMonoidHom.ext fun q ↦ by
    obtain ⟨y, rfl⟩ := mkG q; obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (New.localArtin Gal(New.Ω/F) A v y)
    have hχ1 : χ 1 = 0 := by simpa using hχ_sq 1
    change (New.QZChar.abelianLift (χ 1) _).toAdd = 0; simp [← hg, hχ1])⟩, fun d₁ d₂ ↦ by simp [hΦ₁_mul]⟩
  let Φ : G →+ (G →+ New.QZ) := (QuotientGroup.lift S₂ Φ_hom fun d ⟨c, hc⟩ ↦ by
    subst hc; apply Multiplicative.toAdd.injective; refine AddMonoidHom.ext fun q ↦ ?_
    obtain ⟨y, rfl⟩ := mkG q; obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (New.localArtin Gal(New.Ω/F) A v y)
    change (New.QZChar.abelianLift (χ (c ^ 2)) _).toAdd = 0; simp [← hg, hχ_sq c]).toAdditiveLeft
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]; intro q hq; obtain ⟨d, rfl⟩ := mkG q
    have h_art (y : kˣ) : New.QZChar.abelianLift (χ d) (New.localArtin Gal(New.Ω/F) A v y) = 1 :=
      Multiplicative.toAdd.injective (congrArg (fun f : G →+ New.QZ ↦ f (toG y)) hq)
    have h_all := hA.denseRange_localArtin.equalizer (New.QZChar.continuous_abelianLift (χ d)) continuous_const (funext h_art)
    obtain ⟨c, hc⟩ := emb.toIsLocalGalois.isInvariant.isInvariant (r d) fun g ↦ by
      have hξ0 : ξ d g = 0 := New.QZ.ofZMod_injective (by
        have h := congrArg Multiplicative.toAdd (congrFun h_all g)
        rw [New.QZChar.abelianLift_mk, toAdd_ofAdd, toAdd_one] at h; exact h.trans (map_zero _).symm)
      by_contra hne; simp [ξ, hne] at hξ0
    have hc_sq : c ^ 2 = d.val := (algebraMap k (PadicAlgCl p)).injective (by rw [map_pow, hc, hr d])
    exact congrArg Additive.ofMul ((QuotientGroup.eq_one_iff d).mpr ⟨Units.mk0 c fun h0 ↦ d.ne_zero (by rw [h0, zero_pow two_ne_zero] at hc_sq; exact hc_sq.symm), Units.ext hc_sq⟩)
  have hΦ_surj : Function.Surjective Φ := by
    let := Fintype.ofFinite G; let := Fintype.ofFinite (G →+ New.QZ)
    exact ((Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, New.card_hom_QZ]⟩).2
  have : Finite (kˣ ⧸ H) := Finite.of_surjective (QuotientGroup.lift S₂ (QuotientGroup.mk' H) fun y hy ↦ (QuotientGroup.eq_one_iff y).mpr (hS₂_le hy))
    fun qh ↦ by obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective qh; exact ⟨QuotientGroup.mk y, rfl⟩
  let ψ₀ : kˣ ⧸ H → ZMod 2 := fun q ↦ if q = 1 then 0 else 1
  have hψ₀_mul (q₁ q₂ : kˣ ⧸ H) : ψ₀ (q₁ * q₂) = ψ₀ q₁ + ψ₀ q₂ := by
    let := Fintype.ofFinite (kˣ ⧸ H)
    have hsub : Subsingleton {q : kˣ ⧸ H // q ≠ 1} := Fintype.card_le_one_iff_subsingleton.mp
      (by rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq (1 : kˣ ⧸ H), show Fintype.card (kˣ ⧸ H) = 2 from Nat.card_eq_fintype_card.symm.trans hH_idx])
    by_cases h1 : q₁ = 1 <;> by_cases h2 : q₂ = 1 <;> simp [ψ₀, h1, h2]
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q₁
    have hsq1 : QuotientGroup.mk y * QuotientGroup.mk y = (1 : kˣ ⧸ H) := by rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]; exact hS₂_le ⟨y, by simp [powMonoidHom_apply, sq]⟩
    rw [show q₂ = QuotientGroup.mk y from congrArg Subtype.val (hsub.elim ⟨q₂, h2⟩ ⟨_, h1⟩), hsq1]; simp [h11]
  let ψ_H : G →+ New.QZ := (QuotientGroup.lift S₂
    ⟨⟨fun y ↦ Multiplicative.ofAdd (New.QZ.ofZMod 2 (ψ₀ (QuotientGroup.mk y))), by simp [ψ₀]⟩, fun a b ↦ by simp [hψ₀_mul]⟩
    fun y hy ↦ by
      have h0 : (QuotientGroup.mk y : kˣ ⧸ H) = 1 := (QuotientGroup.eq_one_iff y).mpr (hS₂_le hy)
      change Multiplicative.ofAdd (New.QZ.ofZMod 2 (ψ₀ (QuotientGroup.mk y))) = 1; simp [ψ₀, h0]).toAdditiveLeft
  obtain ⟨qd, hqd⟩ := hΦ_surj ψ_H; obtain ⟨d_v, rfl⟩ := mkG qd
  have hy_iff (y : kˣ) : New.QZChar.abelianLift (χ d_v) (New.localArtin Gal(New.Ω/F) A v y) = 1 ↔ y ∈ H := by
    have hy := congrArg (fun f : G →+ New.QZ ↦ f (toG y)) hqd
    change (New.QZChar.abelianLift (χ d_v) (New.localArtin Gal(New.Ω/F) A v y)).toAdd = New.QZ.ofZMod 2 (ψ₀ (QuotientGroup.mk y)) at hy
    rw [← toAdd_eq_zero, hy, map_eq_zero_iff _ New.QZ.ofZMod_injective]; simp [ψ₀, QuotientGroup.eq_one_iff]
  have hker_idx : (New.QZChar.ker (χ d_v)).index = 2 := by
    let ψ_dv : D →* Multiplicative (ZMod 2) := ⟨⟨fun g ↦ Multiplicative.ofAdd (ξ d_v g), by simp [ξ]⟩, fun g₁ g₂ ↦ by simp [hξ_mul_g]⟩
    have hker_eq : ψ_dv.ker = New.QZChar.ker (χ d_v) := by ext g; change Multiplicative.ofAdd (ξ d_v g) = 1 ↔ New.QZ.ofZMod 2 (ξ d_v g) = 0; rw [map_eq_zero_iff _ New.QZ.ofZMod_injective]; simp
    have hψ_ne : ψ_dv.range ≠ ⊥ := fun hbot ↦ hH_ne_top (eq_top_iff.mpr fun y _ ↦ (hy_iff y).mp <| by
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (New.localArtin Gal(New.Ω/F) A v y)
      have hξ0 : ξ d_v g = 0 := Multiplicative.ofAdd.injective (Subgroup.mem_bot.mp (by rw [← hbot]; exact ⟨g, rfl⟩))
      rw [← hg, New.QZChar.abelianLift_mk]; change Multiplicative.ofAdd (New.QZ.ofZMod 2 (ξ d_v g)) = 1; rw [hξ0, map_zero]; rfl)
    rw [← hker_eq, Subgroup.index_ker, ((Nat.dvd_prime Nat.prime_two).mp (by simpa using Subgroup.card_subgroup_dvd_card ψ_dv.range)).resolve_left fun h1 ↦ hψ_ne (Subgroup.card_eq_one.mp h1)]
  refine ⟨p, hp, alg, j, emb, d_v, r d_v, χ d_v, hr d_v, hy_iff, fun g ↦ ?_, hker_idx, fun ⟨c, hc⟩ ↦ ?_⟩
  · change New.QZ.ofZMod 2 (ξ d_v g) = 0 ↔ g • r d_v = r d_v; rw [map_eq_zero_iff _ New.QZ.ofZMod_injective]
    by_cases hg : g • r d_v = r d_v <;> simp [ξ, hg, one_ne_zero]
  · have h0 : χ d_v = 0 := by rw [show d_v = Units.mk0 c (fun h0 ↦ d_v.ne_zero (by simp [h0] at hc)) ^ 2 from Units.ext (by simp [sq, hc])]; exact hχ_sq _
    have htop : New.QZChar.ker (χ d_v) = ⊤ := eq_top_iff.mpr fun g _ ↦ by change (χ d_v).val g = 0; rw [h0]; rfl
    rw [htop, Subgroup.index_top] at hker_idx; omega

def trQuadFixingSubgroup (F F₀ : Type) [Field F] [Field F₀] [Algebra F F₀]
    [Algebra F New.Ω] [Algebra F₀ New.Ω] [IsScalarTower F F₀ New.Ω] : Subgroup Gal(New.Ω/F) where
  carrier := {g | ∀ x : F₀, g (algebraMap F₀ New.Ω x) = algebraMap F₀ New.Ω x}
  one_mem' _ := rfl
  mul_mem' {a b} h₁ h₂ x := by change a (b _) = _; rw [h₂ x, h₁ x]
  inv_mem' {g} hg x := by change g.symm _ = _; exact g.symm_apply_eq.mpr (hg x).symm

def trQuadFixingEquiv (F F₀ : Type) [Field F] [Field F₀] [Algebra F F₀]
    [Algebra F New.Ω] [Algebra F₀ New.Ω] [IsScalarTower F F₀ New.Ω] :
    Gal(New.Ω/F₀) ≃* trQuadFixingSubgroup F F₀ :=
  ⟨⟨fun g ↦ ⟨g.restrictScalars F, fun x ↦ g.commutes x⟩,
    fun g ↦ { toRingEquiv := g.1.toRingEquiv, commutes' := g.2 },
    fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩, fun _ _ ↦ by ext; rfl⟩

lemma localArtin_localNormAt {F L : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    [Field L] [NumberField L] [Algebra F L] [Algebra L New.Ω] [IsScalarTower F L New.Ω]
    {U : Subgroup Gal(New.Ω/F)} [New.IsProGalois U L New.Ω] (hsmul : ∀ (g : U) (x : New.Ω), g.1 • x = g • x)
    {A : New.ClosurePlace} {v : New.FinPlace F} {w : New.FinPlace L} (hw : w.below F = v) (hw_over : New.IsPlaceOver A w)
    (y : (New.LocField w)ˣ) {g : New.decompGroup U A} (hg : New.localArtin U A w y = g) :
    New.localArtin Gal(New.Ω/F) A v (localNormAt hw y) =
      (⟨g.1.1, New.mem_decompGroup_iff.mpr fun z ↦ by simpa [← hsmul g z] using New.mem_decompGroup_iff.mp g.2 z⟩ :
        New.decompGroup Gal(New.Ω/F) A) := by
  cases hw
  exact (New.IsPlaceOver.isNormCompatible (Γ := U) (Γ' := Gal(New.Ω/F)) (k := F) hw_over U.subtype
    (RingHom.id New.Ω) (fun g x ↦ hsmul g x) fun x ↦ IsScalarTower.algebraMap_apply F L New.Ω x).localArtin_localNorm hg

lemma exists_localNormAt_eq {F L : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    [Field L] [NumberField L] [Algebra F L] [Algebra L New.Ω] [IsScalarTower F L New.Ω]
    {U : Subgroup Gal(New.Ω/F)} [New.IsProGalois U L New.Ω] (hsmul : ∀ (g : U) (x : New.Ω), g.1 • x = g • x)
    {A : New.ClosurePlace} {v : New.FinPlace F} {w : New.FinPlace L} (hw : w.below F = v) (hw_over : New.IsPlaceOver A w)
    (χ : New.QZChar (New.decompGroup Gal(New.Ω/F) A)) {y : (New.LocField v)ˣ}
    (hχ : ∀ g' : New.decompGroup Gal(New.Ω/F) A, χ.val g' = 0 ↔ ∃ g : New.decompGroup U A, g.1.1 = g'.1)
    (hy : New.QZChar.abelianLift χ (New.localArtin Gal(New.Ω/F) A v y) = 1) :
    ∃ z : (New.LocField w)ˣ, localNormAt hw z = y := by
  cases hw
  exact (New.IsPlaceOver.isNormCompatible (Γ := U) (Γ' := Gal(New.Ω/F)) (k := F) hw_over U.subtype
    (RingHom.id New.Ω) (fun g x ↦ hsmul g x) fun x ↦ IsScalarTower.algebraMap_apply F L New.Ω x).exists_localNorm_eq hχ hy

lemma v_localNormAt_pow {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    {v : New.FinPlace F} {w : New.FinPlace L} (hw : w.below F = v) {f : ℕ} (hf : v.q ^ f = w.q) (y : (New.LocField w)ˣ) :
    Valued.v (localNormAt hw y).val = Valued.v y.val ^ f := by
  cases hw; exact New.v_localNorm hf y

end TotallyRealQuadHelpers

end Lib.HilbertGalois.BaseChange
