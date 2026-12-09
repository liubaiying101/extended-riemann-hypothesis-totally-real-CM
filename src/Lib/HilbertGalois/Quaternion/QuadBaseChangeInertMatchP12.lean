module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP11
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section CoreIdentitySplit

lemma centralizer_diagGL2 {E : Type*} [Field E] {a b : Eˣ} (hne : a ≠ b) :
    Subgroup.centralizer {diagGL2 a b} = diagSubgroup E := by
  ext g
  simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq, diagSubgroup,
    Subgroup.mem_mk]
  have hne' : a.1 - b.1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hne (Units.ext h))
  constructor
  · intro hg
    have hg_mat : (diagGL2 a b).1 * g.1 = g.1 * (diagGL2 a b).1 := congrArg Units.val hg
    have h01 := congrFun (congrFun hg_mat 0) 1
    have h10 := congrFun (congrFun hg_mat 1) 0
    simp only [diagGL2_val, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true,
      one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_mul,
      zero_add] at h01 h10
    rw [mul_comm (g 0 1) b.1] at h01
    rw [mul_comm (g 1 0) a.1] at h10
    have e01 : (a.1 - b.1) * g 0 1 = 0 := by linear_combination h01
    have e10 : (a.1 - b.1) * g 1 0 = 0 := by linear_combination -h10
    exact ⟨(mul_eq_zero.mp e01).resolve_left hne', (mul_eq_zero.mp e10).resolve_left hne'⟩
  · rintro ⟨h01, h10⟩
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    change (diagGL2 a b * g).1 i j = (g * diagGL2 a b).1 i j
    fin_cases i <;> fin_cases j <;>
      simp [Units.val_mul, diagGL2_val, Matrix.mul_apply, Fin.sum_univ_two, h01, h10, mul_comm]

lemma twistedCent_diagGL2 {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    {α β : (New.LocField (w.below F))ˣ} (hne : α ≠ β)
    {γ₁ γ₂ : (New.LocField w)ˣ}
    (hγ₁ : γ₁ * Units.map (New.locMap (quadExtGalAut F d).toRingHom hwσ).toMonoidHom γ₁ =
      Units.map (New.locMap (algebraMap F (quadExtField F d)) rfl).toMonoidHom α)
    (hγ₂ : γ₂ * Units.map (New.locMap (quadExtGalAut F d).toRingHom hwσ).toMonoidHom γ₂ =
      Units.map (New.locMap (algebraMap F (quadExtField F d)) rfl).toMonoidHom β) :
    let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
    let ι_GL : GL (Fin 2) (New.LocField (w.below F)) →* GL (Fin 2) (New.LocField w) :=
      Matrix.GeneralLinearGroup.map ι
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    twistedCent σ_loc (diagGL2 γ₁ γ₂) = (diagSubgroup (New.LocField (w.below F))).map ι_GL := by
  intro ι ι_GL σ_loc
  let γ₀ := diagGL2 γ₁ γ₂
  let δ₀ := diagGL2 α β
  have hnorm₀ : ι_GL δ₀ = γ₀ * σ_loc γ₀ := by
    rw [show ι_GL δ₀ = Matrix.GeneralLinearGroup.map ι δ₀ from rfl, map_diagGL2,
      show σ_loc γ₀ = Matrix.GeneralLinearGroup.map _ γ₀ from rfl, map_diagGL2, diagGL2_mul,
      hγ₁, hγ₂]
  have h_inv_σ : ∀ x : GL (Fin 2) (New.LocField w), σ_loc (σ_loc x) = x := fun x ↦ by
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    exact locSigma_involutive F hσ hwσ (x.1 i j)
  have h_σ_δ : σ_loc (ι_GL δ₀) = ι_GL δ₀ := by
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    exact locSigma_comp_locIncl F hwσ (δ₀.1 i j)
  ext g
  simp only [twistedCent, Subgroup.mem_mk, Subgroup.mem_map]
  constructor
  · intro hg
    have hg' : g * γ₀ = γ₀ * σ_loc g := eq_mul_of_mul_inv_eq hg
    have hσg' : σ_loc g * σ_loc γ₀ = σ_loc γ₀ * g := by
      have h := congrArg σ_loc hg'
      simpa only [map_mul, h_inv_σ] using h
    have hcomm : g * (γ₀ * σ_loc γ₀) = (γ₀ * σ_loc γ₀) * g := by
      calc g * (γ₀ * σ_loc γ₀) = (g * γ₀) * σ_loc γ₀ := (mul_assoc _ _ _).symm
        _ = (γ₀ * σ_loc g) * σ_loc γ₀ := by rw [hg']
        _ = γ₀ * (σ_loc g * σ_loc γ₀) := mul_assoc _ _ _
        _ = γ₀ * (σ_loc γ₀ * g) := by rw [hσg']
        _ = (γ₀ * σ_loc γ₀) * g := (mul_assoc _ _ _).symm
    rw [← hnorm₀, show ι_GL δ₀ = Matrix.GeneralLinearGroup.map ι δ₀ from rfl, map_diagGL2] at hcomm
    have hne_w : Units.map ι.toMonoidHom α ≠ Units.map ι.toMonoidHom β := fun h ↦ hne <|
      Units.ext <| ι.injective (congrArg Units.val h)
    have hg_mem_diag : g ∈ Subgroup.centralizer
        {diagGL2 (Units.map ι.toMonoidHom α) (Units.map ι.toMonoidHom β)} := by
      simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
      exact hcomm.symm
    rw [centralizer_diagGL2 hne_w, diagSubgroup_eq_range] at hg_mem_diag
    obtain ⟨t₁, t₂, rfl⟩ := hg_mem_diag
    have h1 : t₁ = Units.map (New.locMap (quadExtGalAut F d).toRingHom hwσ).toMonoidHom t₁ ∧
        t₂ = Units.map (New.locMap (quadExtGalAut F d).toRingHom hwσ).toMonoidHom t₂ := by
      have hg'_mat : (diagGL2 t₁ t₂).1 * γ₀.1 = γ₀.1 * (σ_loc (diagGL2 t₁ t₂)).1 := congrArg Units.val hg'
      have h00 := congrFun (congrFun hg'_mat 0) 0
      have h11 := congrFun (congrFun hg'_mat 1) 1
      change (diagGL2 t₁ t₂ * diagGL2 γ₁ γ₂).1 0 0 =
          (diagGL2 γ₁ γ₂ * σ_loc (diagGL2 t₁ t₂)).1 0 0 at h00
      change (diagGL2 t₁ t₂ * diagGL2 γ₁ γ₂).1 1 1 =
          (diagGL2 γ₁ γ₂ * σ_loc (diagGL2 t₁ t₂)).1 1 1 at h11
      rw [show σ_loc (diagGL2 t₁ t₂) = Matrix.GeneralLinearGroup.map _ (diagGL2 t₁ t₂) from rfl,
        map_diagGL2, diagGL2_mul, diagGL2_mul] at h00 h11
      simp only [diagGL2_val, Matrix.diagonal_apply_eq, Units.val_mul, Units.coe_map] at h00 h11
      have ht1 : t₁.1 = New.locMap (quadExtGalAut F d).toRingHom hwσ t₁.1 :=
        mul_right_cancel₀ γ₁.ne_zero (h00.trans (mul_comm γ₁.1 _))
      have ht2 : t₂.1 = New.locMap (quadExtGalAut F d).toRingHom hwσ t₂.1 :=
        mul_right_cancel₀ γ₂.ne_zero (h11.trans (mul_comm γ₂.1 _))
      exact ⟨Units.ext ht1, Units.ext ht2⟩
    obtain ⟨a, ha⟩ := (fixedPoints_locSigma F hd h2 hσ hwσ t₁.1).mp (congrArg Units.val h1.1).symm
    obtain ⟨b, hb⟩ := (fixedPoints_locSigma F hd h2 hσ hwσ t₂.1).mp (congrArg Units.val h1.2).symm
    have ha_ne : a ≠ 0 := fun h0 ↦ t₁.ne_zero (by rw [← ha, h0, map_zero])
    have hb_ne : b ≠ 0 := fun h0 ↦ t₂.ne_zero (by rw [← hb, h0, map_zero])
    refine ⟨diagGL2 (Units.mk0 a ha_ne) (Units.mk0 b hb_ne),
      (diagSubgroup_eq_range _).mpr ⟨_, _, rfl⟩, ?_⟩
    rw [show ι_GL (diagGL2 _ _) = Matrix.GeneralLinearGroup.map ι (diagGL2 _ _) from rfl, map_diagGL2]
    congr 1
    · exact Units.ext ha
    · exact Units.ext hb
  · rintro ⟨x, hx, rfl⟩
    rw [diagSubgroup_eq_range] at hx
    obtain ⟨a, b, rfl⟩ := hx
    have hσx : σ_loc (ι_GL (diagGL2 a b)) = ι_GL (diagGL2 a b) := by
      apply Units.ext; refine Matrix.ext fun i j ↦ ?_
      exact locSigma_comp_locIncl F hwσ ((diagGL2 a b).1 i j)
    change ι_GL (diagGL2 a b) * γ₀ * (σ_loc (ι_GL (diagGL2 a b)))⁻¹ = γ₀
    rw [hσx]
    have hcomm : ι_GL (diagGL2 a b) * γ₀ = γ₀ * ι_GL (diagGL2 a b) := by
      rw [show ι_GL (diagGL2 a b) = Matrix.GeneralLinearGroup.map ι (diagGL2 a b) from rfl,
        map_diagGL2, diagGL2_mul, diagGL2_mul]
      congr 1 <;> exact mul_comm _ _
    rw [hcomm]; group

lemma diag_maxCompact_aux {K : Type} [Field K] [NumberField K] (u : New.FinPlace K) :
    let U₀ := diagSubgroup (New.LocField u) ⊓ New.localIntGL (Fin 2) u
    IsCompact (U₀ : Set (GL (Fin 2) (New.LocField u))) ∧
      (∀ V : Subgroup (GL (Fin 2) (New.LocField u)),
        V ≤ diagSubgroup (New.LocField u) → IsCompact (V : Set (GL (Fin 2) (New.LocField u))) → V ≤ U₀) := by
  intro U₀
  have hZ_closed : IsClosed (diagSubgroup (New.LocField u) : Set (GL (Fin 2) (New.LocField u))) := by
    have heq : (diagSubgroup (New.LocField u) : Set (GL (Fin 2) (New.LocField u))) =
        ((fun g : GL (Fin 2) (New.LocField u) ↦ g 0 1) ⁻¹' {0}) ∩
        ((fun g : GL (Fin 2) (New.LocField u) ↦ g 1 0) ⁻¹' {0}) := rfl
    rw [heq]
    have hcont (i j : Fin 2) : Continuous (fun g : GL (Fin 2) (New.LocField u) ↦ g i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp
        (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (New.LocField u))))
    exact (isClosed_singleton.preimage (hcont 0 1)).inter (isClosed_singleton.preimage (hcont 1 0))
  refine ⟨(New.isCompact_localIntGL (n := Fin 2) u).of_isClosed_subset
    (hZ_closed.inter (New.isCompact_localIntGL (n := Fin 2) u).isClosed) Set.inter_subset_right, ?_⟩
  intro V hVZ hVcpt g hg
  refine ⟨hVZ hg, ?_⟩
  change g ∈ New.localIntGL (Fin 2) u
  rw [mem_intGL_iff_det_fin2]
  have h_entry_one (x : New.LocField u)
      (hx : ∀ n : ℕ, ∃ k ∈ V, k 0 0 = x ^ n ∨ k 1 1 = x ^ n)
      (hinv : ∀ n : ℕ, ∃ k ∈ V, k 0 0 = (x⁻¹) ^ n ∨ k 1 1 = (x⁻¹) ^ n) :
      Valued.v x = 1 := by
    have hcont0 : Continuous (fun k : GL (Fin 2) (New.LocField u) ↦ k 0 0) :=
      (continuous_apply 0).comp ((continuous_apply 0).comp
        (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (New.LocField u))))
    have hcont1 : Continuous (fun k : GL (Fin 2) (New.LocField u) ↦ k 1 1) :=
      (continuous_apply 1).comp ((continuous_apply 1).comp
        (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (New.LocField u))))
    obtain ⟨N₀, hN₀⟩ := v_bounded_of_isCompact (hVcpt.image hcont0)
    obtain ⟨N₁, hN₁⟩ := v_bounded_of_isCompact (hVcpt.image hcont1)
    let N := max N₀ N₁
    have hbnd (y : New.LocField u)
        (hy : ∀ n : ℕ, ∃ k ∈ V, k 0 0 = y ^ n ∨ k 1 1 = y ^ n) :
        Valued.v y ≤ 1 := by
      by_contra hgt
      rw [not_le] at hgt
      have hne0 : Valued.v y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hgt)
      obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp hne0
      have ha_pos : 0 < Multiplicative.toAdd a := by
        rw [← WithZero.exp_lt_exp]
        change (1 : WithZero (Multiplicative ℤ)) < ↑a
        rwa [ha]
      let n : ℕ := (max N 0).natAbs + 1
      have hn_gt : N < (n : ℤ) := by dsimp only [n]; omega
      have ha1 : (1 : ℤ) ≤ Multiplicative.toAdd a := ha_pos
      have hlt : N < (n : ℤ) * Multiplicative.toAdd a := by nlinarith [hn_gt, ha1]
      obtain ⟨k, hkV, hk0 | hk1⟩ := hy n
      · have hle := hN₀ (k 0 0) ⟨k, hkV, rfl⟩
        rw [hk0, map_pow, ← ha,
          show (a : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd a) from rfl,
          ← WithZero.exp_nsmul, nsmul_eq_mul, WithZero.exp_le_exp] at hle
        exact absurd (hle.trans (le_max_left N₀ N₁)) (not_le.mpr hlt)
      · have hle := hN₁ (k 1 1) ⟨k, hkV, rfl⟩
        rw [hk1, map_pow, ← ha,
          show (a : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd a) from rfl,
          ← WithZero.exp_nsmul, nsmul_eq_mul, WithZero.exp_le_exp] at hle
        exact absurd (hle.trans (le_max_right N₀ N₁)) (not_le.mpr hlt)
    have hv1 : Valued.v x ≤ 1 := hbnd x hx
    have hv2 : Valued.v x⁻¹ ≤ 1 := hbnd x⁻¹ hinv
    rw [map_inv₀] at hv2
    have hge : 1 ≤ Valued.v x := by
      have hx0 : Valued.v x ≠ 0 := by
        intro h0
        have hx_zero : x = 0 := by_contra fun hx_ne ↦ Valued.v.ne_zero_iff.mpr hx_ne h0
        obtain ⟨k, hkV, hk0 | hk1⟩ := hx 1
        · rw [pow_one] at hk0
          obtain ⟨a, b, rfl⟩ := (diagSubgroup_eq_range k).mp (hVZ hkV)
          have ha_eq : a.1 = x := by simpa [diagGL2_val] using hk0
          exact a.ne_zero (ha_eq.trans hx_zero)
        · rw [pow_one] at hk1
          obtain ⟨a, b, rfl⟩ := (diagSubgroup_eq_range k).mp (hVZ hkV)
          have hb_eq : b.1 = x := by simpa [diagGL2_val] using hk1
          exact b.ne_zero (hb_eq.trans hx_zero)
      exact inv_le_one₀ (pos_iff_ne_zero.mpr hx0) |>.mp hv2
    exact le_antisymm hv1 hge
  obtain ⟨a, b, rfl⟩ := (diagSubgroup_eq_range g).mp (hVZ hg)
  have ha1 : Valued.v a.1 = 1 := h_entry_one a.1
    (fun n ↦ ⟨(diagGL2 a b) ^ n, V.pow_mem hg n, Or.inl (by
      clear * -; induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, pow_succ, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
                     simp [diagGL2_val, ih])⟩)
    (fun n ↦ ⟨(diagGL2 a b)⁻¹ ^ n, V.pow_mem (V.inv_mem hg) n, Or.inl (by
      rw [diagGL2_inv]
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, pow_succ, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
                     simp [diagGL2_val, ih])⟩)
  have hb1 : Valued.v b.1 = 1 := h_entry_one b.1
    (fun n ↦ ⟨(diagGL2 a b) ^ n, V.pow_mem hg n, Or.inr (by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, pow_succ, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
                     simp [diagGL2_val, ih])⟩)
    (fun n ↦ ⟨(diagGL2 a b)⁻¹ ^ n, V.pow_mem (V.inv_mem hg) n, Or.inr (by
      rw [diagGL2_inv]
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, pow_succ, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
                     simp [diagGL2_val, ih])⟩)
  refine ⟨fun i j ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [diagGL2_val, ha1, hb1]
  · simp [diagGL2_val, Matrix.det_diagonal, map_mul, ha1, hb1]

def diagLattice {E : Type*} [Field E] (ϖ : Eˣ) : Subgroup (GL (Fin 2) E) where
  carrier := {g | ∃ a b : ℤ, g = diagGL2 (ϖ ^ a) (ϖ ^ b)}
  one_mem' := ⟨0, 0, by
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [diagGL2_val]⟩
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    exact ⟨a₁ + a₂, b₁ + b₂, by rw [diagGL2_mul, zpow_add, zpow_add]⟩
  inv_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by rw [diagGL2_inv, zpow_neg, zpow_neg]⟩

lemma diagLattice_le_diagSubgroup {E : Type*} [Field E] (ϖ : Eˣ) :
    diagLattice ϖ ≤ diagSubgroup E := by
  rintro g ⟨a, b, rfl⟩
  exact (diagSubgroup_eq_range _).mpr ⟨_, _, rfl⟩

lemma diagLattice_mul_U {K : Type} [Field K] [NumberField K] (u : New.FinPlace K)
    (ϖ : (New.LocField u)ˣ) (hϖ : Valued.v ϖ.1 = WithZero.exp (-1)) :
    ∀ z ∈ diagSubgroup (New.LocField u),
      ∃ l ∈ diagLattice ϖ, ∃ x ∈ diagSubgroup (New.LocField u) ⊓ New.localIntGL (Fin 2) u,
        z = l * x := by
  intro z hz
  obtain ⟨a, b, rfl⟩ := (diagSubgroup_eq_range z).mp hz
  have hva : Valued.v a.1 ≠ 0 := Valued.v.ne_zero_iff.mpr a.ne_zero
  have hvb : Valued.v b.1 ≠ 0 := Valued.v.ne_zero_iff.mpr b.ne_zero
  obtain ⟨ea, hea⟩ := WithZero.ne_zero_iff_exists.mp hva
  obtain ⟨eb, heb⟩ := WithZero.ne_zero_iff_exists.mp hvb
  let ka : ℤ := -Multiplicative.toAdd ea
  let kb : ℤ := -Multiplicative.toAdd eb
  let ua : (New.LocField u)ˣ := ϖ ^ (-ka) * a
  let ub : (New.LocField u)ˣ := ϖ ^ (-kb) * b
  have hua : Valued.v ua.1 = 1 := by
    simp only [ua, Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hϖ,
      ← WithZero.exp_zsmul, smul_eq_mul, ← hea]
    rw [show (ea : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ea) from rfl,
      ← WithZero.exp_add]
    change WithZero.exp (-ka * -1 + Multiplicative.toAdd ea) = 1
    simp [ka]
  have hub : Valued.v ub.1 = 1 := by
    simp only [ub, Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hϖ,
      ← WithZero.exp_zsmul, smul_eq_mul, ← heb]
    rw [show (eb : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd eb) from rfl,
      ← WithZero.exp_add]
    change WithZero.exp (-kb * -1 + Multiplicative.toAdd eb) = 1
    simp [kb]
  refine ⟨diagGL2 (ϖ ^ ka) (ϖ ^ kb), ⟨ka, kb, rfl⟩, diagGL2 ua ub, ?_, ?_⟩
  · rw [Subgroup.mem_inf]
    refine ⟨(diagSubgroup_eq_range _).mpr ⟨_, _, rfl⟩, ?_⟩
    rw [mem_intGL_iff_det_fin2]
    refine ⟨fun i j ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [diagGL2_val, hua, hub]
    · simp [diagGL2_val, Matrix.det_diagonal, map_mul, hua, hub]
  · rw [diagGL2_mul]
    congr 1 <;> simp [ua, ub, ← mul_assoc]

lemma diagLattice_disj_U {K : Type} [Field K] [NumberField K] (u : New.FinPlace K)
    (ϖ : (New.LocField u)ˣ) (hϖ : Valued.v ϖ.1 = WithZero.exp (-1)) :
    ∀ x, x ∈ diagLattice ϖ → x ∈ diagSubgroup (New.LocField u) ⊓ New.localIntGL (Fin 2) u →
      x = 1 := by
  rintro _ ⟨a, b, rfl⟩ hx
  rw [Subgroup.mem_inf] at hx
  have hxK := hx.2
  rw [mem_intGL_iff_det_fin2] at hxK
  have h1 := hxK.1 0 0
  have h2 := hxK.1 1 1
  have hdet := hxK.2
  simp only [diagGL2_val, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Units.val_zpow_eq_zpow_val, map_zpow₀, hϖ, ← WithZero.exp_zsmul, smul_eq_mul,
    ← WithZero.exp_zero, WithZero.exp_le_exp] at h1 h2
  simp only [diagGL2_val, Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, hϖ,
    ← WithZero.exp_zsmul, smul_eq_mul, ← WithZero.exp_add, ← WithZero.exp_zero,
    WithZero.exp_inj] at hdet
  have ha0 : a = 0 := by omega
  have hb0 : b = 0 := by omega
  subst ha0 hb0
  apply Units.ext; refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [diagGL2_val]

end CoreIdentitySplit

end Lib.HilbertGalois.QBCI
