module

public import Lib.HilbertGalois.Interface.QuaternionJL
public import Lib.HilbertGalois.Quaternion.DefiniteStab
public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatch
public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatch
public import Lib.HilbertGalois.Quaternion.QuatCuspidalDefs
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.QCT


variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [IsTotallyReal F] in
lemma localCongruence_le_of_le (v₀ : New.FinPlace F) {m₀ m : ℕ} (hm : m₀ ≤ m) :
    New.localCongruence (Fin 2) v₀ m ≤ New.localCongruence (Fin 2) v₀ m₀ := by
  intro g hg
  rw [New.mem_localCongruence] at hg ⊢
  refine ⟨hg.1, fun a b ↦ (hg.2 a b).trans (WithZero.exp_le_exp.mpr ?_)⟩
  omega

omit [IsTotallyReal F] in
lemma divCongruence_le_of_le (D : QuatAlg F) (𝒪 : D.QuatOrder) (v₀ : New.FinPlace F)
    {m₀ m : ℕ} (hm : m₀ ≤ m) :
    divCongruence D 𝒪 v₀ m ≤ divCongruence D 𝒪 v₀ m₀ := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  obtain ⟨y, hy, hxy⟩ := hx.2
  have hu : Valued.v (New.uniformizer v₀ : New.LocField v₀) ≤ 1 := by
    rw [New.v_uniformizer]
    exact WithZero.exp_le_exp.mpr (by omega)
  have hpow : Valued.v ((New.uniformizer v₀ : New.LocField v₀) ^ (m - m₀)) ≤ 1 := by
    rw [map_pow]
    exact pow_le_one₀ zero_le hu
  let π_diff : D.atFinPlace v₀ := algebraMap (New.LocField v₀) (D.atFinPlace v₀)
    ((New.uniformizer v₀ : New.LocField v₀) ^ (m - m₀))
  have hπ_mem : π_diff ∈ D.localOrder 𝒪 v₀ :=
    Subring.subset_closure (Or.inl ⟨⟨(New.uniformizer v₀ : New.LocField v₀) ^ (m - m₀), hpow⟩, rfl⟩)
  refine ⟨π_diff * y, Subring.mul_mem _ hπ_mem hy, ?_⟩
  rw [hxy, ← mul_assoc, ← map_mul, ← pow_add, show m₀ + 1 + (m - m₀) = m + 1 by omega]

/-- Index scaling factor `[K(m₀) : K(m)]` used by `IsLocalSupercuspidalPair_mono_impl`, independent of `(D, 𝒪)`. -/
noncomputable def localSupercuspidalMonoFactor (v₀ : New.FinPlace F) (m₀ m : ℕ) : ℂ :=
  (Nat.card (((New.localCongruence (Fin 2) v₀ m₀).subgroupOf (New.localIntGL (Fin 2) v₀)) ⧸
    ((New.localCongruence (Fin 2) v₀ m).subgroupOf (New.localIntGL (Fin 2) v₀)).subgroupOf
      ((New.localCongruence (Fin 2) v₀ m₀).subgroupOf (New.localIntGL (Fin 2) v₀))) : ℂ)

/-- Monotonicity of `IsLocalSupercuspidalPair` in the congruence level `m₀ ≤ m` with explicit factor
`c' = c_idemp / localSupercuspidalMonoFactor v₀ m₀ m`. -/
theorem IsLocalSupercuspidalPair_mono_explicit {D : QuatAlg F} {𝒪 : D.QuatOrder} {v₀ : New.FinPlace F}
    {ω : (New.LocInt v₀)ˣ →* ℂˣ} {m₀ m : ℕ} {c_idemp : ℂ}
    {f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ} {f_Div : (D.atFinPlace v₀)ˣ → ℂ}
    (h : IsLocalSupercuspidalPair D 𝒪 v₀ ω m₀ c_idemp f_GL2 f_Div) (hm : m₀ ≤ m) :
    IsLocalSupercuspidalPair D 𝒪 v₀ ω m (c_idemp / localSupercuspidalMonoFactor v₀ m₀ m) f_GL2 f_Div := by
  classical
  let _ := ‹NumberField.IsTotallyReal F›
  let K_int := New.localIntGL (Fin 2) v₀
  let H₀ := (New.localCongruence (Fin 2) v₀ m₀).subgroupOf K_int
  let H_m := (New.localCongruence (Fin 2) v₀ m).subgroupOf K_int
  have hle : H_m ≤ H₀ := fun x hx ↦ localCongruence_le_of_le v₀ hm hx
  have hH_m_open : IsOpen (H_m : Set K_int) :=
    (New.isOpen_localCongruence).preimage continuous_subtypeVal
  have hH₀_open : IsOpen (H₀ : Set K_int) :=
    (New.isOpen_localCongruence).preimage continuous_subtypeVal
  have _ : Finite (K_int ⧸ H_m) := Subgroup.quotient_finite_of_isOpen H_m hH_m_open
  have _ : Finite (K_int ⧸ H₀) := Subgroup.quotient_finite_of_isOpen H₀ hH₀_open
  have _ : Fintype (K_int ⧸ H_m) := Fintype.ofFinite _
  have _ : Fintype (K_int ⧸ H₀) := Fintype.ofFinite _
  let π : K_int ⧸ H_m → K_int ⧸ H₀ := fun r ↦
    Quotient.liftOn' r (QuotientGroup.mk (s := H₀)) fun _ _ hab ↦
      QuotientGroup.eq.mpr (hle (QuotientGroup.leftRel_apply.mp hab))
  have hπ_out (r : K_int ⧸ H_m) : (π r).out⁻¹ * r.out ∈ H₀ := by
    apply QuotientGroup.eq.mp
    rw [QuotientGroup.out_eq']
    conv_lhs => rw [← QuotientGroup.out_eq' r]
    rfl
  let e : (K_int ⧸ H_m) ≃ (K_int ⧸ H₀) × (H₀ ⧸ H_m.subgroupOf H₀) :=
    { toFun r := (π r, QuotientGroup.mk ⟨(π r).out⁻¹ * r.out, hπ_out r⟩)
      invFun p := QuotientGroup.mk (p.1.out * p.2.out.1)
      left_inv r := by
        obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (H_m.subgroupOf H₀)
          ⟨(π r).out⁻¹ * r.out, hπ_out r⟩
        have hk_eq : (QuotientGroup.mk (s := H_m.subgroupOf H₀) ⟨(π r).out⁻¹ * r.out, hπ_out r⟩).out.1 =
            (π r).out⁻¹ * r.out * k.1 := by
          simpa [Subgroup.coe_mul] using congrArg (fun x : H₀ ↦ (x : K_int)) hk
        dsimp only
        rw [hk_eq, show (π r).out * ((π r).out⁻¹ * r.out * k.1) = r.out * k.1 by group]
        conv_rhs => rw [← QuotientGroup.out_eq' r]
        exact QuotientGroup.eq.mpr (by rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]; exact H_m.inv_mem k.2)
      right_inv p := by
        rcases p with ⟨q₀, x⟩
        obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul H_m (q₀.out * x.out.1)
        have hπ_eq : π (QuotientGroup.mk (q₀.out * x.out.1)) = q₀ := by
          change QuotientGroup.mk (s := H₀) (q₀.out * x.out.1) = q₀
          conv_rhs => rw [← QuotientGroup.out_eq' q₀]
          exact QuotientGroup.eq.mpr (by simp)
        have hout : (QuotientGroup.mk (s := H_m) (q₀.out * x.out.1)).out = q₀.out * x.out.1 * u := hu
        refine Prod.ext hπ_eq ?_
        simp_rw [hπ_eq]
        conv_rhs => rw [← QuotientGroup.out_eq' x]
        apply QuotientGroup.eq.mpr
        rw [Subgroup.mem_subgroupOf]
        change ((q₀.out⁻¹ * (QuotientGroup.mk (s := H_m) (q₀.out * x.out.1)).out)⁻¹ * x.out.1) ∈ H_m
        rw [hout, show (q₀.out⁻¹ * (q₀.out * x.out.1 * (u : K_int)))⁻¹ * x.out.1 = (u : K_int)⁻¹ by group]
        exact H_m.inv_mem u.2 }
  have _ : Finite (H₀ ⧸ H_m.subgroupOf H₀) :=
    Finite.of_surjective (fun r : K_int ⧸ H_m ↦ (e r).2) fun x ↦ ⟨e.symm (QuotientGroup.mk 1, x), by simp⟩
  have _ : Fintype (H₀ ⧸ H_m.subgroupOf H₀) := Fintype.ofFinite _
  let d : ℕ := Nat.card (H₀ ⧸ H_m.subgroupOf H₀)
  have hd_pos : 0 < d := Nat.card_pos
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  refine ⟨div_ne_zero h.c_ne_zero hd_ne, h.eval_one_ne_zero, h.supp_gl2,
    fun u hu g ↦ h.biinv_gl2 u (localCongruence_le_of_le v₀ hm hu) g, h.conj_gl2, h.cent_gl2,
    fun g ↦ ?_, h.supp_div, fun u hu x ↦ h.biinv_div u (divCongruence_le_of_le D 𝒪 v₀ hm hu) x,
    h.conj_div, h.cent_div, h.split_vanish, h.ell_match⟩
  have hterm (q₀ : K_int ⧸ H₀) (x : H₀ ⧸ H_m.subgroupOf H₀) :
      f_GL2 (e.symm (q₀, x)).out.1 * f_GL2 ((e.symm (q₀, x)).out.1⁻¹ * g) =
        f_GL2 q₀.out.1 * f_GL2 (q₀.out.1⁻¹ * g) := by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul H_m (q₀.out * x.out.1)
    have hout : (e.symm (q₀, x)).out.1 = q₀.out.1 * (x.out.1.1 * u.1.1) := by
      have hu1 := congrArg (fun y : K_int ↦ (y : GL (Fin 2) (New.LocField v₀))) hu
      simpa [e, Subgroup.coe_mul, mul_assoc] using hu1
    have hmem : x.out.1.1 * u.1.1 ∈ New.localCongruence (Fin 2) v₀ m₀ :=
      (New.localCongruence (Fin 2) v₀ m₀).mul_mem x.out.2 (localCongruence_le_of_le v₀ hm u.2)
    rw [hout, (h.biinv_gl2 _ hmem _).2, _root_.mul_inv_rev, mul_assoc,
      (h.biinv_gl2 _ ((New.localCongruence (Fin 2) v₀ m₀).inv_mem hmem) _).1]
  rw [← Equiv.tsum_eq e.symm, tsum_fintype, Fintype.sum_prod_type]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    show Fintype.card (H₀ ⧸ H_m.subgroupOf H₀) = d from Fintype.card_eq_nat_card]
  rw [← Finset.mul_sum, ← mul_assoc, show localSupercuspidalMonoFactor v₀ m₀ m = (d : ℂ) from rfl,
    div_mul_cancel₀ _ hd_ne]
  simpa [tsum_fintype] using h.idemp_gl2 g

theorem IsLocalSupercuspidalPair_mono_impl {D : QuatAlg F} {𝒪 : D.QuatOrder} {v₀ : New.FinPlace F}
    {ω : (New.LocInt v₀)ˣ →* ℂˣ} {m₀ m : ℕ} {c_idemp : ℂ}
    {f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ} {f_Div : (D.atFinPlace v₀)ˣ → ℂ}
    (h : IsLocalSupercuspidalPair D 𝒪 v₀ ω m₀ c_idemp f_GL2 f_Div) (hm : m₀ ≤ m) :
    ∃ c' : ℂ, IsLocalSupercuspidalPair D 𝒪 v₀ ω m c' f_GL2 f_Div :=
  ⟨_, IsLocalSupercuspidalPair_mono_explicit h hm⟩

omit [IsTotallyReal F] in
lemma withZero_lt_one_iff_le_exp_neg_one (x : WithZero (Multiplicative ℤ)) :
    x < 1 ↔ x ≤ WithZero.exp (-1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [← WithZero.exp_log hx, ← WithZero.exp_zero, WithZero.exp_lt_exp, WithZero.exp_le_exp]
    omega

/-- Universal existence of `IsLocalSupercuspidalPair` with `(c_idemp, f_GL2)` independent of `(D, 𝒪)`. -/
theorem exists_localSupercuspidalPair_universal (v₀ : New.FinPlace F)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (m : ℕ)
    (hω_triv : ∀ u : (New.LocInt v₀)ˣ,
      Valued.v ((u : New.LocField v₀) - 1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) → ω u = 1) :
    ∃ (c_idemp : ℂ) (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ),
      ∀ (D : QuatAlg F) (𝒪 : D.QuatOrder), D.IsMaximalOrder 𝒪 → ¬ D.IsSplitAtFinPlace v₀ →
        ∃ f_Div : (D.atFinPlace v₀)ˣ → ℂ,
          IsLocalSupercuspidalPair D 𝒪 v₀ ω m c_idemp f_GL2 f_Div := by
  by_cases h0 : ∀ u : (New.LocInt v₀)ˣ, Valued.v ((u : New.LocField v₀) - 1) < 1 → ω u = 1
  · obtain ⟨c₀, f_GL2, hall⟩ := exists_localSupercuspidalPair_depth0_universal v₀ ω h0
    refine ⟨c₀ / localSupercuspidalMonoFactor v₀ 0 m, f_GL2, fun D 𝒪 hmax hram ↦ ?_⟩
    obtain ⟨f_Div, hpair0⟩ := hall D 𝒪 hmax hram
    exact ⟨f_Div, IsLocalSupercuspidalPair_mono_explicit hpair0 (Nat.zero_le m)⟩
  · push Not at h0
    obtain ⟨u₀, hu₀_lt, hu₀_ne⟩ := h0
    have hm_pos : 1 ≤ m := by
      by_contra! hm0
      have hm_eq : m = 0 := by omega
      subst hm_eq
      exact hu₀_ne (hω_triv u₀ ((withZero_lt_one_iff_le_exp_neg_one _).mp hu₀_lt))
    let S : Finset ℕ := (Finset.range (m + 1)).filter fun j ↦
      1 ≤ j ∧ ∃ u : (New.LocInt v₀)ˣ,
        Valued.v ((u : New.LocField v₀) - 1) ≤ WithZero.exp (-(j : ℤ)) ∧ ω u ≠ 1
    have h1_mem : 1 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl, u₀, ?_, hu₀_ne⟩
      exact (withZero_lt_one_iff_le_exp_neg_one _).mp hu₀_lt
    let m_ω : ℕ := S.max' ⟨1, h1_mem⟩
    have hm_mem : m_ω ∈ S := S.max'_mem ⟨1, h1_mem⟩
    have hm_range := (Finset.mem_filter.mp hm_mem).1
    have hm_spec := (Finset.mem_filter.mp hm_mem).2
    have hm_le : m_ω ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_range)
    have hω_triv' : ∀ u : (New.LocInt v₀)ˣ,
        Valued.v ((u : New.LocField v₀) - 1) ≤ WithZero.exp (-((m_ω + 1 : ℕ) : ℤ)) → ω u = 1 := by
      intro u hu
      by_cases htop : m_ω = m
      · exact hω_triv u (htop ▸ hu)
      · by_contra hne
        have hmem_succ : m_ω + 1 ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by omega, u, by simpa using hu, hne⟩
        have hle_max : m_ω + 1 ≤ m_ω := S.le_max' (m_ω + 1) hmem_succ
        omega
    obtain ⟨c₀, f_GL2, hall⟩ := exists_localSupercuspidalPair_depthM_universal v₀ ω
      m_ω hm_spec.1 hm_spec.2 hω_triv'
    refine ⟨c₀ / localSupercuspidalMonoFactor v₀ m_ω m, f_GL2, fun D 𝒪 hmax hram ↦ ?_⟩
    obtain ⟨f_Div, hpairM⟩ := hall D 𝒪 hmax hram
    exact ⟨f_Div, IsLocalSupercuspidalPair_mono_explicit hpairM hm_le⟩

/-- Universal existence of `IsLocalSupercuspidalPair` for ANY smooth character
`ω : (New.LocInt v₀)ˣ →* ℂˣ` trivial on `1 + ϖ^{m+1} 𝓞_{v₀}`. -/
theorem exists_localSupercuspidalPair (D : QuatAlg F) (𝒪 : D.QuatOrder)
    (hmax : D.IsMaximalOrder 𝒪) (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (m : ℕ)
    (hω_triv : ∀ u : (New.LocInt v₀)ˣ,
      Valued.v ((u : New.LocField v₀) - 1) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) → ω u = 1) :
    ∃ (c_idemp : ℂ) (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ) (f_Div : (D.atFinPlace v₀)ˣ → ℂ),
      IsLocalSupercuspidalPair D 𝒪 v₀ ω m c_idemp f_GL2 f_Div := by
  obtain ⟨c_idemp, f_GL2, hall⟩ := exists_localSupercuspidalPair_universal v₀ ω m hω_triv
  obtain ⟨f_Div, hpair⟩ := hall D 𝒪 hmax hram
  exact ⟨c_idemp, f_GL2, f_Div, hpair⟩

omit [IsTotallyReal F] in
lemma evalAt_singleQuatUnit_self' {D : QuatAlg F} (v : New.FinPlace F)
    (x : (D.atFinPlace v)ˣ) : D.evalAt v (D.singleQuatUnit v x) = x :=
  Units.ext <| QuaternionAlgebra.ext (by change (1 + New.singleAdele v ((x : D.atFinPlace v).re - 1)) v = _; simp)
    (by change (New.singleAdele v (x : D.atFinPlace v).imI) v = _; simp)
    (by change (New.singleAdele v (x : D.atFinPlace v).imJ) v = _; simp)
    (by change (New.singleAdele v (x : D.atFinPlace v).imK) v = _; simp)

omit [IsTotallyReal F] in
lemma evalAt_singleQuatUnit_ne' {D : QuatAlg F} {v w : New.FinPlace F} (h : w ≠ v)
    (x : (D.atFinPlace v)ˣ) : D.evalAt w (D.singleQuatUnit v x) = 1 :=
  Units.ext <| QuaternionAlgebra.ext
    (by change (1 + New.singleAdele v ((x : D.atFinPlace v).re - 1)) w = 1; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele v (x : D.atFinPlace v).imI) w = 0; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele v (x : D.atFinPlace v).imJ) w = 0; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele v (x : D.atFinPlace v).imK) w = 0; simp [New.singleAdele_of_ne h])

omit [IsTotallyReal F] in
lemma quatAdelic_ext' {D : QuatAlg F} {x y : D.QuatAdelic}
    (h : ∀ w : New.FinPlace F, D.evalAt w x = D.evalAt w y) : x = y :=
  Units.ext <| QuaternionAlgebra.ext
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).re) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imI) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imJ) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imK) (h w))

omit [IsTotallyReal F] in
lemma continuous_evalAt_quat (D : QuatAlg F) (v : New.FinPlace F) :
    Continuous (D.evalAt v) := by
  let _ := isTopologicalRing_adelicRing D
  let _ : TopologicalSpace (D.atFinPlace v) := instTopologicalSpaceQuat
  refine Continuous.units_map _ ?_
  rw [continuous_induced_rng]
  have ⟨h0, h1, h2, h3⟩ := continuous_iff_quat.mp (continuous_id : Continuous (id : D.AdelicRing → _))
  have hev : Continuous (New.evalAt v : New.𝔸f F → New.LocField v) := New.continuous_evalAt v
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact hev.comp h0
  · exact hev.comp h1
  · exact hev.comp h2
  · exact hev.comp h3

omit [IsTotallyReal F] in
lemma continuous_singleQuatUnit (D : QuatAlg F) (v : New.FinPlace F) :
    Continuous (D.singleQuatUnit v) := by
  let _ := isTopologicalRing_adelicRing D
  let _ : TopologicalSpace (D.atFinPlace v) := instTopologicalSpaceQuat
  refine Continuous.units_map _ ?_
  have hp : Continuous (QuaternionAlgebra.equivTuple (algebraMap F (New.LocField v) D.a) 0
      (algebraMap F (New.LocField v) D.b) : D.atFinPlace v → Fin 4 → New.LocField v) :=
    continuous_induced_dom
  have h0 : Continuous fun x : D.atFinPlace v ↦ x.re := (continuous_apply 0).comp hp
  have h1 : Continuous fun x : D.atFinPlace v ↦ x.imI := (continuous_apply 1).comp hp
  have h2 : Continuous fun x : D.atFinPlace v ↦ x.imJ := (continuous_apply 2).comp hp
  have h3 : Continuous fun x : D.atFinPlace v ↦ x.imK := (continuous_apply 3).comp hp
  have hs : Continuous (New.singleAdele v : New.LocField v → New.𝔸f F) :=
    New.continuous_singleAdele v
  refine continuous_iff_quat.mpr ⟨?_, hs.comp h1, hs.comp h2, hs.comp h3⟩
  change Continuous fun x : D.atFinPlace v ↦ 1 + New.singleAdele v (x.re - 1)
  fun_prop

omit [IsTotallyReal F] in
lemma continuous_algEquiv_mat (D : QuatAlg F) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) :
    Continuous φ_v ∧ Continuous φ_v.symm := by
  let _ : TopologicalSpace (D.atFinPlace v) := instTopologicalSpaceQuat
  have hp : Continuous (QuaternionAlgebra.equivTuple (algebraMap F (New.LocField v) D.a) 0
      (algebraMap F (New.LocField v) D.b) : D.atFinPlace v → Fin 4 → New.LocField v) :=
    continuous_induced_dom
  have h0 : Continuous fun x : D.atFinPlace v ↦ x.re := (continuous_apply 0).comp hp
  have h1 : Continuous fun x : D.atFinPlace v ↦ x.imI := (continuous_apply 1).comp hp
  have h2 : Continuous fun x : D.atFinPlace v ↦ x.imJ := (continuous_apply 2).comp hp
  have h3 : Continuous fun x : D.atFinPlace v ↦ x.imK := (continuous_apply 3).comp hp
  let b : Fin 4 → D.atFinPlace v := ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]
  have hdecomp (x : D.atFinPlace v) :
      x = x.re • b 0 + x.imI • b 1 + x.imJ • b 2 + x.imK • b 3 := by
    ext <;> simp [b, Algebra.smul_def]
  constructor
  · refine continuous_matrix fun i j ↦ ?_
    have heq : (fun x : D.atFinPlace v ↦ φ_v x i j) = fun x ↦
        x.re * φ_v (b 0) i j + x.imI * φ_v (b 1) i j +
        x.imJ * φ_v (b 2) i j + x.imK * φ_v (b 3) i j := by
      ext1 x
      conv_lhs => rw [hdecomp x]
      simp [map_add, map_smul]
    rw [heq]; fun_prop
  · rw [continuous_induced_rng]
    refine continuous_pi fun k ↦ ?_
    have hm (M : Matrix (Fin 2) (Fin 2) (New.LocField v)) :
        M = ∑ i : Fin 2, ∑ j : Fin 2, M i j • Matrix.single i j (1 : New.LocField v) := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.sum_apply, Fin.sum_univ_two, Matrix.single_apply]
    have heq : ∀ M : Matrix (Fin 2) (Fin 2) (New.LocField v),
        QuaternionAlgebra.equivTuple _ _ _ (φ_v.symm M) k =
        ∑ i : Fin 2, ∑ j : Fin 2, M i j *
          QuaternionAlgebra.equivTuple _ _ _ (φ_v.symm (Matrix.single i j (1 : New.LocField v))) k := by
      intro M
      conv_lhs => rw [hm M, map_sum]
      simp_rw [map_sum, map_smul]
      fin_cases k <;> simp
    have heq_fn : (fun M : Matrix (Fin 2) (Fin 2) (New.LocField v) ↦
        QuaternionAlgebra.equivTuple _ _ _ (φ_v.symm M) k) =
        fun M ↦ ∑ i : Fin 2, ∑ j : Fin 2, M i j *
          QuaternionAlgebra.equivTuple _ _ _ (φ_v.symm (Matrix.single i j (1 : New.LocField v))) k :=
      funext heq
    change Continuous fun M : Matrix (Fin 2) (Fin 2) (New.LocField v) ↦
      QuaternionAlgebra.equivTuple _ _ _ (φ_v.symm M) k
    rw [heq_fn]
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      ((continuous_apply_apply i j).comp continuous_id).mul continuous_const

omit [IsTotallyReal F] in
lemma finite_decompQuotient_localIntGL (v : New.FinPlace F)
    (x₀ : GL (Fin 2) (New.LocField v)) :
    Finite (DoubleCoset.DecompQuotient (New.localIntGL (Fin 2) v) (New.localIntGL (Fin 2) v) x₀) := by
  let Kv := New.localIntGL (Fin 2) v
  have hopen : IsOpen (Kv : Set (GL (Fin 2) (New.LocField v))) := New.isOpen_localIntGL v
  have hcpt : IsCompact (Kv : Set (GL (Fin 2) (New.LocField v))) := New.isCompact_localIntGL v
  have : DiscreteTopology (GL (Fin 2) (New.LocField v) ⧸ Kv) :=
    QuotientGroup.discreteTopology hopen
  have hdc : IsCompact (DoubleCoset.doubleCoset x₀ (Kv : Set _) Kv) :=
    (hcpt.mul isCompact_singleton).mul hcpt
  let img : Set (GL (Fin 2) (New.LocField v) ⧸ Kv) :=
    (QuotientGroup.mk : GL (Fin 2) (New.LocField v) → _) '' DoubleCoset.doubleCoset x₀ Kv Kv
  have : Finite img := (hdc.image QuotientGroup.continuous_mk).finite_of_discrete.to_subtype
  refine Finite.of_injective (fun q : DoubleCoset.DecompQuotient Kv Kv x₀ ↦
    (⟨((q.out : GL (Fin 2) (New.LocField v)) * x₀),
      ⟨_, DoubleCoset.mem_doubleCoset.mpr ⟨q.out, q.out.2, 1, Kv.one_mem, by simp⟩, rfl⟩⟩ : img)) ?_
  exact fun q₁ q₂ h ↦ DoubleCoset.mk_out_mul_injective Kv Kv x₀ (congrArg Subtype.val h)

omit [IsTotallyReal F] in
lemma eval_singleQuatUnit_mem_of_isMaximalCompactAt' (D : QuatAlg F) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (K : Subgroup D.QuatAdelic) (hK_max : IsMaximalCompactAt D K v φ_v) {k : D.QuatAdelic}
    (hk : k ∈ K) : D.singleQuatUnit v (D.evalAt v k) ∈ K := by
  obtain ⟨gk, hgk⟩ := hK_max.2 k hk
  have hge : D.evalAt v k = Units.map φ_v.symm.toMonoidHom
      (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) gk) :=
    Units.ext <| by simpa using congrArg Units.val (congrArg (Units.map φ_v.symm.toMonoidHom) hgk.symm)
  rw [hge]; exact hK_max.1 gk

omit [IsTotallyReal F] in
lemma decompQuotient_cast_mk {G : Type*} [Group G] {H₁ H₂ : Subgroup G}
    (h : H₁ = H₂) (g₀ : G) (x : H₁) :
    Equiv.cast (congrArg (fun H : Subgroup G ↦ DoubleCoset.DecompQuotient H H g₀) h)
      (QuotientGroup.mk (s := (ConjAct.toConjAct g₀ • H₁).subgroupOf H₁) x) =
      QuotientGroup.mk (s := (ConjAct.toConjAct g₀ • H₂).subgroupOf H₂) ⟨x.1, h ▸ x.2⟩ := by
  subst h; rfl

end Lib.HilbertGalois.QCT
