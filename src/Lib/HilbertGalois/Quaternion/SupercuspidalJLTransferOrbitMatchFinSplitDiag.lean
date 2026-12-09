module

public import Lib.Adelic.Adeles.Basic
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFin
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFinSplitDiagAux
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFinSplitDiagBase
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Rank-2 lattice finiteness in `GL₂(F_{v₀})` (`finite_split_torus_quot_of_two_vecs`)

Uses `split_torus_diag_data` and `finite_zz_quot_rank2` to prove finiteness of `T_loc ⧸ (L_loc ⊔ U)`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain NumberField Matrix
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F]

/-- Explicit diagonalization and finite-index lattice quotient for a split `γ ∈ GL₂(F_{v₀})`. -/
theorem finite_split_torus_quot_of_two_vecs (v₀ : New.FinPlace F)
    {γ : GL (Fin 2) (New.LocField v₀)} {r₁ r₂ : New.LocField v₀} (hr12 : r₁ ≠ r₂)
    (htr : Matrix.trace γ.val = r₁ + r₂) (hnrd : (γ.det : New.LocField v₀) = r₁ * r₂)
    (L_loc U : Subgroup (Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀)))))
    (hU_open : IsOpen (U : Set (Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀))))))
    (hz₀ : ∃ z ∈ L_loc, ∃ c : (New.LocField v₀)ˣ,
      z.1 = Matrix.GeneralLinearGroup.scalar (Fin 2) c ∧ Valued.v (c : New.LocField v₀) ≠ 1)
    (htu : ∃ t ∈ L_loc, ∃ c d : New.LocField v₀,
      t.1.val = c • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) + d • γ.val ∧
      Valued.v (c + d * r₁) ≠ Valued.v (c + d * r₂)) :
    Finite (Subgroup.centralizer ({γ} : Set (GL (Fin 2) (New.LocField v₀))) ⧸ (L_loc ⊔ U)) := by
  let K := New.LocField v₀
  let T_loc := Subgroup.centralizer ({γ} : Set (GL (Fin 2) K))
  obtain ⟨diagHom, diagInv, hdiag_inj, hdiag_inv_l, hdiag_inv_r, hdiagInv_cont, hdiag_lin⟩ :=
    split_torus_diag_data v₀ hr12 htr hnrd
  let _ : CommGroup T_loc :=
    { mul_comm x y := hdiag_inj (by rw [map_mul, map_mul, mul_comm]) }
  let vPair : T_loc →* Multiplicative (ℤ × ℤ) :=
    { toFun x := Multiplicative.ofAdd
        (WithZero.log (Valued.v ((diagHom x).1 : K)), WithZero.log (Valued.v ((diagHom x).2 : K)))
      map_one' := by simp [map_one]
      map_mul' x y := by
        have hn (u : Kˣ) : Valued.v (u : K) ≠ 0 := Valued.v.ne_zero_iff.mpr u.ne_zero
        simp only [map_mul, Prod.fst_mul, Prod.snd_mul, Units.val_mul,
          WithZero.log_mul (hn _) (hn _)]; rfl }
  let K_diag : Subgroup T_loc := vPair.ker
  have hKdiag_cpt : IsCompact (K_diag : Set T_loc) := by
    let S₁ := {u : Kˣ | Valued.v u.1 = 1}
    have hS₁ : IsCompact S₁ := locInt_units_isCompact v₀
    have heq : (K_diag : Set T_loc) = diagInv '' (S₁ ×ˢ S₁) := by
      ext x; constructor
      · intro hx
        have hx' : (WithZero.log (Valued.v ((diagHom x).1 : K)),
            WithZero.log (Valued.v ((diagHom x).2 : K))) = (0, 0) :=
          Multiplicative.ofAdd.injective (MonoidHom.mem_ker.mp hx)
        have h1_log : WithZero.log (Valued.v ((diagHom x).1 : K)) = 0 := congrArg Prod.fst hx'
        have h2_log : WithZero.log (Valued.v ((diagHom x).2 : K)) = 0 := congrArg Prod.snd hx'
        have h1 : Valued.v ((diagHom x).1 : K) = 1 := by
          rw [← WithZero.exp_log (Valued.v.ne_zero_iff.mpr (diagHom x).1.ne_zero),
            h1_log, WithZero.exp_zero]
        have h2 : Valued.v ((diagHom x).2 : K) = 1 := by
          rw [← WithZero.exp_log (Valued.v.ne_zero_iff.mpr (diagHom x).2.ne_zero),
            h2_log, WithZero.exp_zero]
        exact ⟨diagHom x, ⟨h1, h2⟩, hdiag_inv_r x⟩
      · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
        change vPair (diagInv p) = 1
        dsimp [vPair]; rw [hdiag_inv_l, hp1, hp2, WithZero.log_one]; rfl
    rw [heq]; exact (hS₁.prod hS₁).image hdiagInv_cont
  have _ : Finite (K_diag ⧸ (K_diag ⊓ U).subgroupOf K_diag) :=
    finite_quot_inf_of_compact_open K_diag U hKdiag_cpt hU_open
  let H_zz : AddSubgroup (ℤ × ℤ) :=
    { carrier := {p | Multiplicative.ofAdd p ∈ L_loc.map vPair}
      zero_mem' := ⟨1, L_loc.one_mem, map_one vPair⟩
      add_mem' := by rintro a b ⟨x, hx, hxa⟩ ⟨y, hy, hyb⟩; exact ⟨x * y, L_loc.mul_mem hx hy, by rw [map_mul, hxa, hyb]; rfl⟩
      neg_mem' := by rintro a ⟨x, hx, hxa⟩; exact ⟨x⁻¹, L_loc.inv_mem hx, by rw [map_inv, hxa]; rfl⟩ }
  have hfin_zz : Finite ((ℤ × ℤ) ⧸ H_zz) := by
    obtain ⟨z, hzL, c, hzc, hcv⟩ := hz₀
    have hz_lin : z.1.val = (c : K) • (1 : Matrix (Fin 2) (Fin 2) K) + (0 : K) • γ.val := by
      rw [hzc, Matrix.GeneralLinearGroup.coe_scalar]; ext i j; fin_cases i <;> fin_cases j <;> simp
    obtain ⟨hz1, hz2⟩ := hdiag_lin z hz_lin
    have hz1' : ((diagHom z).1 : K) = c := by simpa using hz1
    have hz2' : ((diagHom z).2 : K) = c := by simpa using hz2
    let e₀ : ℤ := WithZero.log (Valued.v (c : K))
    have he₀ : e₀ ≠ 0 := fun h0 ↦ hcv <| by
      rw [← WithZero.exp_log (Valued.v.ne_zero_iff.mpr c.ne_zero), show WithZero.log (Valued.v (c : K)) = 0 from h0,
        WithZero.exp_zero]
    have hmem0 : (e₀, e₀) ∈ H_zz := ⟨z, hzL, by simp [vPair, hz1', hz2', e₀]⟩
    obtain ⟨t, htL, c', d', htc, htv⟩ := htu
    obtain ⟨ht1, ht2⟩ := hdiag_lin t htc
    let e₁ : ℤ := WithZero.log (Valued.v ((diagHom t).1 : K))
    let e₂ : ℤ := WithZero.log (Valued.v ((diagHom t).2 : K))
    have he12 : e₁ ≠ e₂ := fun h12 ↦ htv <| by
      have h1 : Valued.v (c' + d' * r₁) = WithZero.exp e₁ := by
        rw [← ht1, WithZero.exp_log (Valued.v.ne_zero_iff.mpr (diagHom t).1.ne_zero)]
      have h2 : Valued.v (c' + d' * r₂) = WithZero.exp e₂ := by
        rw [← ht2, WithZero.exp_log (Valued.v.ne_zero_iff.mpr (diagHom t).2.ne_zero)]
      rw [h1, h2, h12]
    exact finite_zz_quot_rank2 e₀ e₁ e₂ he₀ he12 H_zz hmem0 ⟨t, htL, by simp [vPair, e₁, e₂]⟩
  have _ : Finite (T_loc ⧸ (K_diag ⊔ L_loc)) := by
    let ψ : T_loc ⧸ (K_diag ⊔ L_loc) → (ℤ × ℤ) ⧸ H_zz :=
      Quotient.lift (fun x : T_loc ↦ QuotientAddGroup.mk (Multiplicative.toAdd (vPair x)))
        fun a b hab ↦ QuotientAddGroup.eq.mpr <| by
          obtain ⟨k, hk, l, hl, hkl⟩ := Subgroup.mem_sup.mp (QuotientGroup.leftRel_apply.mp hab)
          refine ⟨l, hl, ?_⟩
          have h1 : vPair (a⁻¹ * b) = vPair l := by rw [← hkl, map_mul, MonoidHom.mem_ker.mp hk, one_mul]
          have h2 : vPair l = (vPair a)⁻¹ * vPair b := by rw [← h1, map_mul, map_inv]
          exact h2
    refine Finite.of_injective ψ fun a b hab ↦ ?_
    induction a using Quotient.inductionOn' with | h x =>
    induction b using Quotient.inductionOn' with | h y =>
    obtain ⟨l, hl, hvl⟩ := QuotientAddGroup.eq.mp hab
    apply QuotientGroup.eq.mpr
    have hker : (x⁻¹ * y) * l⁻¹ ∈ K_diag := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_inv]
      have hvl' : vPair l = (vPair x)⁻¹ * vPair y := by
        calc vPair l = Multiplicative.ofAdd (-(Multiplicative.toAdd (vPair x)) + Multiplicative.toAdd (vPair y)) := hvl
          _ = (vPair x)⁻¹ * vPair y := rfl
      rw [hvl']; group
    rw [show x⁻¹ * y = ((x⁻¹ * y) * l⁻¹) * l by group]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hker) (Subgroup.mem_sup_right hl)
  let _ (H : Subgroup T_loc) : H.Normal :=
    ⟨fun n hn g ↦ by rw [mul_comm g n, mul_inv_cancel_right]; exact hn⟩
  let toQ : T_loc ⧸ (L_loc ⊔ U) → T_loc ⧸ (K_diag ⊔ L_loc ⊔ U) :=
    QuotientGroup.map (L_loc ⊔ U) (K_diag ⊔ L_loc ⊔ U) (MonoidHom.id T_loc)
      (sup_le (le_sup_right.trans le_sup_left) le_sup_right)
  have _ : Finite (T_loc ⧸ (K_diag ⊔ L_loc ⊔ U)) :=
    Finite.of_surjective (QuotientGroup.map (K_diag ⊔ L_loc) (K_diag ⊔ L_loc ⊔ U) (MonoidHom.id T_loc) le_sup_left)
      fun q ↦ by induction q using Quotient.inductionOn' with | h x => exact ⟨QuotientGroup.mk x, rfl⟩
  have _ : Finite ((K_diag ⊔ L_loc ⊔ U : Subgroup T_loc) ⧸ (L_loc ⊔ U).subgroupOf (K_diag ⊔ L_loc ⊔ U)) := by
    let fK : K_diag ⧸ (K_diag ⊓ U).subgroupOf K_diag →
        (K_diag ⊔ L_loc ⊔ U : Subgroup T_loc) ⧸ (L_loc ⊔ U).subgroupOf (K_diag ⊔ L_loc ⊔ U) :=
      Quotient.lift (fun k : K_diag ↦ QuotientGroup.mk (Subgroup.inclusion (le_sup_left.trans le_sup_left) k))
        fun a b hab ↦ QuotientGroup.eq.mpr (Subgroup.mem_sup_right (QuotientGroup.leftRel_apply.mp hab).2)
    refine Finite.of_surjective fK fun q ↦ ?_
    induction q using Quotient.inductionOn' with | h y =>
    obtain ⟨w, hw, u, hu, hwu⟩ := Subgroup.mem_sup.mp y.2
    obtain ⟨k, hk, l, hl, rfl⟩ := Subgroup.mem_sup.mp hw
    refine ⟨QuotientGroup.mk ⟨k, hk⟩, QuotientGroup.eq.mpr ?_⟩
    change k⁻¹ * y.1 ∈ L_loc ⊔ U
    rw [show k⁻¹ * y.1 = l * u by rw [← hwu]; group]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hl) (Subgroup.mem_sup_right hu)
  let mapT : T_loc ⧸ (L_loc ⊔ U) → (T_loc ⧸ (K_diag ⊔ L_loc ⊔ U)) ×
      ((K_diag ⊔ L_loc ⊔ U : Subgroup T_loc) ⧸ (L_loc ⊔ U).subgroupOf (K_diag ⊔ L_loc ⊔ U)) :=
    fun q ↦
      let q1 := toQ q
      (q1, QuotientGroup.mk ⟨_, QuotientGroup.eq.mp
        ((QuotientGroup.out_eq' q1).trans (by
          change toQ q = QuotientGroup.mk (s := K_diag ⊔ L_loc ⊔ U) q.out
          conv_lhs => rw [← QuotientGroup.out_eq' q]
          rfl))⟩)
  refine Finite.of_injective mapT fun a b h ↦ ?_
  have h1 := congrArg Prod.fst h; have h2 := QuotientGroup.eq.mp (congrArg Prod.snd h)
  dsimp only [mapT] at h1 h2
  change ((toQ a).out⁻¹ * a.out)⁻¹ * ((toQ b).out⁻¹ * b.out) ∈ L_loc ⊔ U at h2
  rw [h1] at h2
  have h_eq : ((toQ b).out⁻¹ * a.out)⁻¹ * ((toQ b).out⁻¹ * b.out) = a.out⁻¹ * b.out := by group
  rw [h_eq] at h2
  rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq]; exact h2

end Lib.HilbertGalois.SJL
