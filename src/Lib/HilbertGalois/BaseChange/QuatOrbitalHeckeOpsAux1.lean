module

public import Lib.HilbertGalois.BaseChange.LocalTameHeckeSum
import Lib.Adelic.Hecke.ClassSums
import Lib.HilbertGalois.BaseChange.LocalTameHeckeRel
import Lib.HilbertGalois.BaseChange.LocalTameLevelCosets
import Lib.HilbertGalois.BaseChange.LocalWildOrbitalHelpers
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Auxiliary local Hecke operator lemmas and wild-level power law
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section HeckeOpsAux1

variable {F : Type} [Field F] [NumberField F]

lemma heckeOpsAux_evalAt_singleQuatUnit_self (D : QuatAlg F) (u : New.FinPlace F)
    (x : (D.atFinPlace u)ˣ) : D.evalAt u (D.singleQuatUnit u x) = x :=
  Units.ext <| QuaternionAlgebra.ext
    (by change (1 + New.singleAdele u ((x : D.atFinPlace u).re - 1)) u = _; simp)
    (by change (New.singleAdele u (x : D.atFinPlace u).imI) u = _; simp)
    (by change (New.singleAdele u (x : D.atFinPlace u).imJ) u = _; simp)
    (by change (New.singleAdele u (x : D.atFinPlace u).imK) u = _; simp)

lemma heckeOpsAux_evalAt_singleQuatUnit_ne (D : QuatAlg F) {u w : New.FinPlace F} (hw : w ≠ u)
    (x : (D.atFinPlace u)ˣ) : D.evalAt w (D.singleQuatUnit u x) = 1 :=
  Units.ext <| QuaternionAlgebra.ext
    (by change (1 + New.singleAdele u ((x : D.atFinPlace u).re - 1)) w = 1; simp [hw])
    (by change (New.singleAdele u (x : D.atFinPlace u).imI) w = 0; simp [hw])
    (by change (New.singleAdele u (x : D.atFinPlace u).imJ) w = 0; simp [hw])
    (by change (New.singleAdele u (x : D.atFinPlace u).imK) w = 0; simp [hw])

lemma heckeOpsAux_eq_of_forall_evalAt (D : QuatAlg F) {x y : D.QuatAdelic}
    (h : ∀ w : New.FinPlace F, D.evalAt w x = D.evalAt w y) : x = y :=
  Units.ext <| QuaternionAlgebra.ext
    (by ext1 w; exact congrArg (fun z : (D.atFinPlace w)ˣ ↦ (z : D.atFinPlace w).re) (h w))
    (by ext1 w; exact congrArg (fun z : (D.atFinPlace w)ˣ ↦ (z : D.atFinPlace w).imI) (h w))
    (by ext1 w; exact congrArg (fun z : (D.atFinPlace w)ˣ ↦ (z : D.atFinPlace w).imJ) (h w))
    (by ext1 w; exact congrArg (fun z : (D.atFinPlace w)ˣ ↦ (z : D.atFinPlace w).imK) (h w))

lemma heckeOpsAux_quatHeckeOp_right_inv_of_local_reps {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {u : New.FinPlace F} {φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)}
    {L_u : Subgroup (GL (Fin 2) (New.LocField u))} (hlev : IsLocalLevelAt D K u φ_u L_u)
    {g₀ : GL (Fin 2) (New.LocField u)} {ι : Type*} [Fintype ι] {a : ι → GL (Fin 2) (New.LocField u)}
    (hcover : ∀ k ∈ L_u, ∃ i, (a i)⁻¹ * (k * g₀) ∈ L_u)
    {V : Type*} [AddCommGroup V] [Module ℂ V] {f : D.QuatAdelic → V}
    (hf : ∀ k ∈ K, ∀ g : D.QuatAdelic, f (g * k) = f g) :
    ∀ k ∈ K, ∀ g : D.QuatAdelic,
      quatHeckeOp (quatLocEmb D u φ_u g₀) K f (g * k) =
        quatHeckeOp (quatLocEmb D u φ_u g₀) K f g := by
  let img := Set.range fun i : ι ↦ (quatLocEmb D u φ_u (a i) : D.QuatAdelic ⧸ K)
  have : Finite img := (Set.finite_range _).to_subtype
  have hfin : Finite (DecompQuotient K K (quatLocEmb D u φ_u g₀)) := by
    refine Finite.of_injective (fun v : DecompQuotient K K (quatLocEmb D u φ_u g₀) ↦
      (⟨((v.out : D.QuatAdelic) * quatLocEmb D u φ_u g₀ : D.QuatAdelic ⧸ K), ?_⟩ : img))
      (fun _ _ h ↦ mk_out_mul_injective K K _ (congrArg Subtype.val h))
    let κ := Units.map φ_u.toMonoidHom (D.evalAt u v.out)
    obtain ⟨i, hi⟩ := hcover κ (hlev.2 v.out v.out.2)
    let k_loc := quatLocEmb D u φ_u κ
    let k_off := (v.out : D.QuatAdelic) * k_loc⁻¹
    have hk_loc : k_loc ∈ K := hlev.1 κ (hlev.2 v.out v.out.2)
    have hk_loc_eq : k_loc = D.singleQuatUnit u (D.evalAt u v.out) :=
      congrArg (D.singleQuatUnit u) (Units.ext (by simp [κ]))
    have hev_off : D.evalAt u k_off = 1 := by
      simp [k_off, hk_loc_eq, heckeOpsAux_evalAt_singleQuatUnit_self]
    have hcomm : Commute k_off (quatLocEmb D u φ_u (κ * g₀)) :=
      heckeOpsAux_eq_of_forall_evalAt D fun w ↦ by
        by_cases hw : w = u
        · subst hw; simp [hev_off]
        · simp [quatLocEmb, heckeOpsAux_evalAt_singleQuatUnit_ne D hw]
    have hk_eq : (v.out : D.QuatAdelic) * quatLocEmb D u φ_u g₀ =
        quatLocEmb D u φ_u (κ * g₀) * k_off := by
      rw [show (v.out : D.QuatAdelic) = k_off * k_loc by simp [k_off], mul_assoc,
        show k_loc * quatLocEmb D u φ_u g₀ = quatLocEmb D u φ_u (κ * g₀) from by
          simp [k_loc], hcomm.eq]
    refine ⟨i, QuotientGroup.eq.mpr ?_⟩
    rw [hk_eq, show (quatLocEmb D u φ_u (a i))⁻¹ * (quatLocEmb D u φ_u (κ * g₀) * k_off) =
      quatLocEmb D u φ_u ((a i)⁻¹ * (κ * g₀)) * k_off by simp [map_mul, map_inv, mul_assoc]]
    exact mul_mem (hlev.1 _ hi) (mul_mem v.out.2 (inv_mem hk_loc))
  let : Fintype (DecompQuotient K K (quatLocEmb D u φ_u g₀)) := Fintype.ofFinite _
  intro k hk x
  simp only [quatHeckeOp, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_apply,
    quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk]
  refine Fintype.sum_equiv (MulAction.toPerm (⟨k, hk⟩ : K)) _ _ fun v ↦ ?_
  let S := (ConjAct.toConjAct (quatLocEmb D u φ_u g₀) • K).subgroupOf K
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul S (⟨k, hk⟩ * v.out)
  have hmk : (QuotientGroup.mk (s := S) (⟨k, hk⟩ * v.out) :
      DecompQuotient K K (quatLocEmb D u φ_u g₀)) = (⟨k, hk⟩ : K) • v := by
    change (⟨k, hk⟩ : K) • (QuotientGroup.mk (s := S) v.out :
      DecompQuotient K K (quatLocEmb D u φ_u g₀)) = _; rw [QuotientGroup.out_eq']
  rw [hmk] at hn
  have hout : (((⟨k, hk⟩ : K) • v).out : D.QuatAdelic) = k * (v.out : D.QuatAdelic) * n := by
    simpa [Subgroup.coe_mul, mul_assoc] using congrArg Subtype.val hn
  rw [MulAction.toPerm_apply, show x * ((((⟨k, hk⟩ : K) • v).out : D.QuatAdelic) *
      quatLocEmb D u φ_u g₀) = (x * k * ((v.out : D.QuatAdelic) * quatLocEmb D u φ_u g₀)) *
      ((quatLocEmb D u φ_u g₀)⁻¹ * (n : D.QuatAdelic) * quatLocEmb D u φ_u g₀) by rw [hout]; group]
  exact (hf _ (conj_mem_of_stabilizer _ n) _).symm

lemma heckeOpsAux_finite_decompQuotient_loc {u : New.FinPlace F}
    {K_loc : Subgroup (GL (Fin 2) (New.LocField u))}
    (hopen : IsOpen (K_loc : Set (GL (Fin 2) (New.LocField u))))
    (hcomp : IsCompact (K_loc : Set (GL (Fin 2) (New.LocField u))))
    (g : GL (Fin 2) (New.LocField u)) : Finite (DecompQuotient K_loc K_loc g) := by
  have : DiscreteTopology (GL (Fin 2) (New.LocField u) ⧸ K_loc) :=
    QuotientGroup.discreteTopology hopen
  have hdc : IsCompact (doubleCoset g (K_loc : Set (GL (Fin 2) (New.LocField u))) K_loc) :=
    (hcomp.mul isCompact_singleton).mul hcomp
  let img := (QuotientGroup.mk : _ → GL (Fin 2) (New.LocField u) ⧸ K_loc) ''
    doubleCoset g (K_loc : Set _) K_loc
  have : Finite img := ((hdc.image QuotientGroup.continuous_mk).finite_of_discrete).to_subtype
  exact Finite.of_injective (fun v : DecompQuotient K_loc K_loc g ↦
    (⟨((v.out : GL (Fin 2) (New.LocField u)) * g : _ ⧸ K_loc),
      ⟨_, mem_doubleCoset.mpr ⟨v.out, v.out.2, 1, K_loc.one_mem, by simp⟩, rfl⟩⟩ : img))
    fun _ _ h ↦ mk_out_mul_injective K_loc K_loc g (congrArg Subtype.val h)

private def upperPowRep {u : New.FinPlace F} (x : (New.LocField u)ˣ) :
    (n : ℕ) → (Fin n → New.ResField u) → GL (Fin 2) (New.LocField u)
  | 0, _ => 1
  | n + 1, b => tameUpperRep x (b 0) * upperPowRep x n (b ∘ Fin.succ)

private def upperPowVal {u : New.FinPlace F} (x : (New.LocField u)ˣ) :
    (n : ℕ) → (Fin n → New.ResField u) → New.LocField u
  | 0, _ => 0
  | n + 1, b => tameResLift u (b 0) + x.val * upperPowVal x n (b ∘ Fin.succ)

private lemma upperPowVal_le {u : New.FinPlace F} {x : (New.LocField u)ˣ}
    (hx : Valued.v x.val = WithZero.exp (-1)) :
    ∀ (n : ℕ) (b : Fin n → New.ResField u), Valued.v (upperPowVal x n b) ≤ 1
  | 0, _ => by simp [upperPowVal]
  | n + 1, b => (Valuation.map_add _ _ _).trans (max_le (val_tameResLift_le u _) (by
      rw [Valuation.map_mul, hx]
      exact mul_le_one' (by rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by omega))
        (upperPowVal_le hx n _)))

private lemma upperPowRep_eq {u : New.FinPlace F} {x : (New.LocField u)ˣ} :
    ∀ (n : ℕ) (b : Fin n → New.ResField u),
      upperPowRep x n b =
        Matrix.GeneralLinearGroup.upperRightHom (upperPowVal x n b) * TauCeti.diagGL ![x ^ n, 1]
  | 0, _ => by ext i j; fin_cases i <;> fin_cases j <;> simp [upperPowRep, upperPowVal]
  | n + 1, b => by
    have hcomm : TauCeti.diagGL ![x, 1] *
        Matrix.GeneralLinearGroup.upperRightHom (upperPowVal x n (b ∘ Fin.succ)) =
        Matrix.GeneralLinearGroup.upperRightHom (x.val * upperPowVal x n (b ∘ Fin.succ)) *
          TauCeti.diagGL ![x, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hdiag : TauCeti.diagGL ![x, 1] * TauCeti.diagGL ![x ^ n, 1] =
        TauCeti.diagGL ![x ^ (n + 1), 1] := by
      rw [← map_mul]; congr 1; ext i; fin_cases i <;> simp [pow_succ']
    rw [upperPowRep, upperPowRep_eq n (b ∘ Fin.succ), tameUpperRep, upperPowVal,
      mul_assoc _ (TauCeti.diagGL ![x, 1]), ← mul_assoc (TauCeti.diagGL ![x, 1]), hcomm,
      mul_assoc, hdiag, ← mul_assoc, AddChar.map_add_eq_mul]

private lemma upperPowRep_coset_reps {u : New.FinPlace F} {x : (New.LocField u)ˣ}
    (hx : Valued.v x.val = WithZero.exp (-1)) {J : Subgroup (GL (Fin 2) (New.LocField u))}
    (hJ_gamma0 : J ≤ locGamma0 u 1)
    (hJ_unip : ∀ g : GL (Fin 2) (New.LocField u),
      g.val 0 0 = 1 → g.val 1 0 = 0 → g.val 1 1 = 1 → Valued.v (g.val 0 1) ≤ 1 → g ∈ J)
    (hJ_conj : ∀ g ∈ J, Valued.v (g.val 0 1) ≤ WithZero.exp (-1) →
      (TauCeti.diagGL ![x, 1])⁻¹ * g * TauCeti.diagGL ![x, 1] ∈ J) (n : ℕ) :
    (∀ b : Fin n → New.ResField u, ∃ k₁ ∈ J, ∃ k₂ ∈ J,
      upperPowRep x n b = k₁ * TauCeti.diagGL ![x ^ n, 1] * k₂) ∧
    (∀ k ∈ J, ∃ b : Fin n → New.ResField u,
      (upperPowRep x n b)⁻¹ * (k * TauCeti.diagGL ![x ^ n, 1]) ∈ J) ∧
    (∀ b b' : Fin n → New.ResField u,
      (upperPowRep x n b)⁻¹ * upperPowRep x n b' ∈ J → b = b') := by
  refine ⟨fun b ↦ ⟨Matrix.GeneralLinearGroup.upperRightHom (upperPowVal x n b),
      hJ_unip _ (by simp) (by simp) (by simp) (by simpa using upperPowVal_le hx n b), 1, one_mem _,
      by simp [upperPowRep_eq]⟩, ?_, ?_⟩
  · induction n with
    | zero => intro k hk; exact ⟨Fin.elim0, by
        simpa [upperPowRep, show TauCeti.diagGL ![(1 : (New.LocField u)ˣ), 1] = 1 by
          ext i j; fin_cases i <;> fin_cases j <;> simp] using hk⟩
    | succ n ih =>
      intro k hk
      obtain ⟨_, hcov1, _⟩ := tameLevel_coset_reps hx hJ_gamma0 hJ_unip hJ_conj
      obtain ⟨b₀, hb₀⟩ := hcov1 k hk
      obtain ⟨b', hb'⟩ := ih _ hb₀
      refine ⟨Fin.cons b₀ b', ?_⟩
      have hdiag : TauCeti.diagGL ![x ^ (n + 1), 1] =
          TauCeti.diagGL ![x, 1] * TauCeti.diagGL ![x ^ n, 1] := by
        rw [← map_mul]; congr 1; ext i; fin_cases i <;> simp [pow_succ']
      rw [upperPowRep, Fin.cons_zero, show Fin.cons b₀ b' ∘ Fin.succ = b' by ext i; simp,
        mul_inv_rev, hdiag]
      simpa [mul_assoc] using hb'
  · have hinj_max : ∀ m (b b' : Fin m → New.ResField u),
        (upperPowRep x m b)⁻¹ * upperPowRep x m b' ∈ locMaxCompact u → b = b' := by
      intro m; induction m with
      | zero => intro b b' _; exact Subsingleton.elim b b'
      | succ m ih =>
        intro b b' hmem
        have h01 := (entries_of_mem_locMaxCompact hmem).1 0 1
        have hinv_ur : ∀ r : New.LocField u, (Matrix.GeneralLinearGroup.upperRightHom r)⁻¹ =
            Matrix.GeneralLinearGroup.upperRightHom (-r) := fun r ↦ inv_eq_of_mul_eq_one_left
          (by rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one])
        have h01_eq : ((upperPowRep x (m + 1) b)⁻¹ * upperPowRep x (m + 1) b').val 0 1 =
            ((x ^ (m + 1))⁻¹ : (New.LocField u)ˣ).val *
              (upperPowVal x (m + 1) b' - upperPowVal x (m + 1) b) := by
          rw [upperPowRep_eq, upperPowRep_eq, mul_inv_rev,
            show (TauCeti.diagGL ![x ^ (m + 1), 1])⁻¹ *
              (Matrix.GeneralLinearGroup.upperRightHom (upperPowVal x (m + 1) b))⁻¹ *
              (Matrix.GeneralLinearGroup.upperRightHom (upperPowVal x (m + 1) b') *
                TauCeti.diagGL ![x ^ (m + 1), 1]) = (TauCeti.diagGL ![x ^ (m + 1), 1])⁻¹ *
              Matrix.GeneralLinearGroup.upperRightHom
                (upperPowVal x (m + 1) b' - upperPowVal x (m + 1) b) *
              TauCeti.diagGL ![x ^ (m + 1), 1] by
            rw [hinv_ur, sub_eq_neg_add, AddChar.map_add_eq_mul]; group,
            Units.val_mul, Units.val_mul, show (TauCeti.diagGL ![x ^ (m + 1), 1])⁻¹ =
              TauCeti.diagGL ![(x ^ (m + 1))⁻¹, 1] from by
            rw [← map_inv]; congr 1; ext i; fin_cases i <;> simp]
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        have hx_pow : Valued.v ((x ^ (m + 1) : (New.LocField u)ˣ).val) =
            WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by simp [hx, ← WithZero.exp_nsmul]
        have hr_diff : Valued.v (upperPowVal x (m + 1) b' - upperPowVal x (m + 1) b) ≤
            WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
          rw [h01_eq, Valuation.map_mul, Units.val_inv_eq_inv_val, map_inv₀, hx_pow] at h01
          calc Valued.v (upperPowVal x (m + 1) b' - upperPowVal x (m + 1) b)
              = WithZero.exp (-((m + 1 : ℕ) : ℤ)) * ((WithZero.exp (-((m + 1 : ℕ) : ℤ)))⁻¹ *
                  Valued.v (upperPowVal x (m + 1) b' - upperPowVal x (m + 1) b)) := by
                rw [← mul_assoc, mul_inv_cancel₀ (by simp), one_mul]
            _ ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) * 1 := by gcongr
            _ = _ := mul_one _
        have hlt1 : WithZero.exp (-1 : ℤ) < (1 : WithZero (Multiplicative ℤ)) := by
          rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
        have hb0 : b 0 = b' 0 := tameResLift_eq_of_val_sub_lt <| by
          rw [← Valuation.map_neg, neg_sub, show tameResLift u (b' 0) - tameResLift u (b 0) =
              (upperPowVal x (m + 1) b' - upperPowVal x (m + 1) b) -
                x.val * (upperPowVal x m (b' ∘ Fin.succ) - upperPowVal x m (b ∘ Fin.succ)) by
            simp only [upperPowVal]; ring]
          refine (Valuation.map_sub _ _ _).trans_lt (max_lt_iff.mpr ⟨
            hr_diff.trans_lt ((WithZero.exp_le_exp.mpr (by omega)).trans_lt hlt1), ?_⟩)
          rw [Valuation.map_mul, hx]
          exact (mul_le_of_le_one_right' ((Valuation.map_sub _ _ _).trans
            (max_le (upperPowVal_le hx m _) (upperPowVal_le hx m _)))).trans_lt hlt1
        have hbs := ih (b ∘ Fin.succ) (b' ∘ Fin.succ) (by
          simpa [upperPowRep, hb0, mul_inv_rev, mul_assoc] using hmem)
        ext i; exact Fin.cases hb0 (fun j ↦ congrFun hbs j) i
    exact fun b b' hmem ↦ hinj_max n b b' (locGamma0_le_locMaxCompact u 1 (hJ_gamma0 hmem))

lemma heckeOpsAux_locWildLevel_tame_hyps {u : New.FinPlace F} {r' : ℕ} (hr' : 0 < r')
    {H U₂ : Subgroup (New.LocField u)ˣ}
    (hU₂_unit : ∀ z ∈ U₂, Valued.v (z : New.LocField u) = 1)
    (hU₂_cong : ∀ z : New.LocField u, Valued.v (z - 1) ≤ WithZero.exp (-(r' : ℤ)) →
      ∃ a : (New.LocField u)ˣ, a ∈ U₂ ∧ (a : New.LocField u) = z)
    {x : (New.LocField u)ˣ} (hx : Valued.v x.val = WithZero.exp (-1)) :
    let J := locWildLevel u r' H U₂ hU₂_unit hU₂_cong
    J ≤ locGamma0 u 1 ∧
    (∀ g : GL (Fin 2) (New.LocField u),
      g.val 0 0 = 1 → g.val 1 0 = 0 → g.val 1 1 = 1 → Valued.v (g.val 0 1) ≤ 1 → g ∈ J) ∧
    (∀ g ∈ J, Valued.v (g.val 0 1) ≤ WithZero.exp (-1) →
      (TauCeti.diagGL ![x, 1])⁻¹ * g * TauCeti.diagGL ![x, 1] ∈ J) := by
  refine ⟨fun g hg ↦ ?_, fun g h00 h10 h11 h01 ↦ ?_, fun g hg hg01 ↦ ?_⟩
  · obtain ⟨M, rfl, hM⟩ := hg.1
    exact ⟨M, rfl, hM.trans (WithZero.exp_le_exp.mpr (by omega))⟩
  · obtain ⟨M, hM⟩ := mem_locMaxCompact_of_entries g
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11])
      (by simp [Matrix.det_fin_two, h00, h10, h11])
    exact ⟨⟨M, hM, by simp [h10]⟩,
      by rw [show Matrix.GeneralLinearGroup.det g = 1 from Units.ext <| by
        simp [Matrix.det_fin_two, h00, h10, h11]]; exact H.one_mem,
      1, U₂.one_mem, by simp [h11]⟩
  · obtain ⟨hg0, hgdet, ua, hua, hua_eq⟩ := hg
    obtain ⟨hent, hdet, h10⟩ := mem_locGamma0_iff.mp hg0
    let M' := (TauCeti.diagGL ![x, 1])⁻¹ * g * TauCeti.diagGL ![x, 1]
    have hinv_diag : (TauCeti.diagGL ![x, 1])⁻¹ = TauCeti.diagGL ![x⁻¹, 1] := by
      rw [← map_inv]; congr 1; ext i; fin_cases i <;> simp
    have hM'_ent : M'.val =
        !![g.val 0 0, (x⁻¹ : (New.LocField u)ˣ).val * g.val 0 1; x.val * g.val 1 0, g.val 1 1] := by
      refine Matrix.ext fun i j ↦ ?_
      dsimp only [M']; rw [Units.val_mul, Units.val_mul, hinv_diag, TauCeti.diagGL_coe,
        TauCeti.diagGL_coe]
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first
        | rw [mul_assoc, mul_comm (g.val 0 0), ← mul_assoc, inv_mul_cancel₀ x.ne_zero, one_mul]
        | ring
    have hM'_det : M'.det = g.det := by simp [M', mul_assoc, mul_comm g.det]
    have hM'_det_val : M'.val.det = g.val.det := by simpa using congrArg Units.val hM'_det
    have hx_le : Valued.v x.val ≤ 1 := by
      rw [hx, ← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by omega)
    refine ⟨mem_locGamma0_iff.mpr ⟨fun i j ↦ ?_, hM'_det_val ▸ hdet, ?_⟩,
      by rw [hM'_det]; exact hgdet, ua, hua, by rw [hM'_ent]; simpa using hua_eq⟩
    · rw [hM'_ent]; fin_cases i <;> fin_cases j <;> simp
      · exact hent 0 0
      · rw [hx, show (WithZero.exp (-1 : ℤ) : WithZero (Multiplicative ℤ))⁻¹ = WithZero.exp 1 by
            rw [← WithZero.exp_neg]; rfl]
        exact (mul_le_mul_of_nonneg_left hg01 zero_le).trans_eq
          (by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero])
      · exact mul_le_one' hx_le (hent 1 0)
      · exact hent 1 1
    · rw [hM'_ent]; simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        Valuation.map_mul]
      exact (mul_le_of_le_one_left' hx_le).trans h10

theorem heckeOpsAux_quatHeckeOp_wild_pow {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {u : New.FinPlace F}
    {φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)}
    {r' : ℕ} (hr' : 0 < r') {H U₂ : Subgroup (New.LocField u)ˣ}
    (hU₂_unit : ∀ z ∈ U₂, Valued.v (z : New.LocField u) = 1)
    (hU₂_cong : ∀ z : New.LocField u, Valued.v (z - 1) ≤ WithZero.exp (-(r' : ℤ)) →
      ∃ a : (New.LocField u)ˣ, a ∈ U₂ ∧ (a : New.LocField u) = z)
    (hlev : IsLocalLevelAt D K u φ_u (locWildLevel u r' H U₂ hU₂_unit hU₂_cong))
    {x : (New.LocField u)ˣ} (hx : Valued.v x.val = WithZero.exp (-1)) {M : ℕ} (_ : 1 ≤ M)
    {V : Type*} [AddCommGroup V] [Module ℂ V] {f : D.QuatAdelic → V}
    (hf : ∀ k ∈ K, ∀ g : D.QuatAdelic, f (g * k) = f g) :
    (quatHeckeOp (D.diagAtPlace u φ_u x 1) K ^ M) f =
      quatHeckeOp (D.diagAtPlace u φ_u (x ^ M) 1) K f := by
  classical
  have : Fintype (New.ResField u) := Fintype.ofFinite _
  obtain ⟨hγ0, hunip, hconj⟩ := heckeOpsAux_locWildLevel_tame_hyps hr' hU₂_unit hU₂_cong hx
  have hpow : ∀ m : ℕ,
      (quatHeckeOp (D.diagAtPlace u φ_u x 1) K ^ m) f =
        ∑ b : Fin m → New.ResField u, quatRightTranslate (quatLocEmb D u φ_u (upperPowRep x m b)) f ∧
      (∀ k ∈ K, ∀ g : D.QuatAdelic,
        (quatHeckeOp (D.diagAtPlace u φ_u x 1) K ^ m) f (g * k) =
          (quatHeckeOp (D.diagAtPlace u φ_u x 1) K ^ m) f g) := by
    intro m; induction m with
    | zero => exact ⟨by rw [pow_zero, one_apply_eq_self, Fintype.sum_unique]; simp [upperPowRep,
        quatRightTranslate], hf⟩
    | succ m ih =>
      obtain ⟨ih_sum, ih_inv⟩ := ih
      have hinv' : ∀ k ∈ K, ∀ g : D.QuatAdelic,
          (quatHeckeOp (D.diagAtPlace u φ_u x 1) K ^ (m + 1)) f (g * k) =
            (quatHeckeOp (D.diagAtPlace u φ_u x 1) K ^ (m + 1)) f g := by
        obtain ⟨_, hcov1, _⟩ := tameLevel_coset_reps hx hγ0 hunip hconj
        rw [pow_succ', mul_apply_eq_comp, ← quatLocEmb_diagGL x 1]
        exact heckeOpsAux_quatHeckeOp_right_inv_of_local_reps hlev hcov1 ih_inv
      refine ⟨?_, hinv'⟩
      rw [pow_succ', mul_apply_eq_comp, quatHeckeOp_eq_tameExplicitU hlev hγ0 hunip hx hconj
        ih_inv, tameExplicitU, finsum_eq_sum_of_fintype, LinearMap.sum_apply, ih_sum]
      let e : New.ResField u × (Fin m → New.ResField u) ≃ (Fin (m + 1) → New.ResField u) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun b ↦ (b 0, b ∘ Fin.succ)
          left_inv := fun ⟨a, b⟩ ↦ by ext <;> simp
          right_inv := fun b ↦ by ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i }
      rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun b' _ ↦ ?_
      ext1 g; simp [e, upperPowRep, quatRightTranslate, map_mul, mul_assoc]
  obtain ⟨hmem, hcover, hinj⟩ := upperPowRep_coset_reps hx hγ0 hunip hconj M
  rw [(hpow M).1, ← quatLocEmb_diagGL (x ^ M) 1,
    quatHeckeOp_eq_sum_of_local_reps hlev hmem hcover hinj hf]

end HeckeOpsAux1

end Lib.HilbertGalois.BaseChange
